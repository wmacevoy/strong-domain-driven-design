"""PLAY: the ABI rule of queue item 48, (4), on strong/stats/domain.h of a directory laid out as hi is. Usage: abi_lint.py DIR"""
import re, subprocess, sys
import clang.cindex as ci
from clang.cindex import CursorKind as K, TypeKind as T, ExceptionSpecificationKind as E

PRIM = {T.BOOL, T.CHAR_S, T.SCHAR, T.UCHAR, T.SHORT, T.USHORT, T.INT, T.UINT, T.LONG, T.ULONG,
        T.LONGLONG, T.ULONGLONG, T.FLOAT, T.DOUBLE, T.VOID}

def allowed(t):
    t = t.get_canonical()
    if t.kind in (T.LVALUEREFERENCE, T.RVALUEREFERENCE):
        t = t.get_pointee().get_canonical()
    if t.kind in (T.POINTER, T.MEMBERPOINTER, T.CONSTANTARRAY, T.INCOMPLETEARRAY):
        return False
    if t.kind in PRIM:
        return True
    name = t.spelling.replace("const ", "")
    return name.startswith("std::") or name.startswith("Strong::")

def in_abi(c):
    p, names = c.semantic_parent, []
    while p is not None and p.kind != K.TRANSLATION_UNIT:
        names.append(p.spelling); p = p.semantic_parent
    names.reverse()
    return names[:1] == ["Strong"] and "imp" not in names

def check(c, refused, root, declared):
    for d in c.get_children():
        if d.location.file is None or not d.location.file.name.startswith(root):
            continue
        if d.kind in (K.NAMESPACE, K.CLASS_DECL, K.STRUCT_DECL):
            check(d, refused, root, declared); continue
        if d.kind not in (K.FUNCTION_DECL, K.CXX_METHOD, K.CONSTRUCTOR):
            continue
        if d.kind != K.FUNCTION_DECL and d.access_specifier != ci.AccessSpecifier.PUBLIC:
            continue
        if not in_abi(d) or d.spelling == "invariant":
            continue
        # an override of a standard base's method is the standard's interface, not the domain's
        if d.kind == K.CXX_METHOD and any(t.spelling == "override" for t in d.get_tokens()) and any(
                b.kind == K.CXX_BASE_SPECIFIER and b.type.get_canonical().spelling.startswith("std::")
                for b in d.semantic_parent.get_children()):
            continue
        where = "%s:%d %s" % (d.location.file.name[len(root):], d.location.line, d.displayname)
        for a in d.get_arguments():
            if not allowed(a.type):
                refused.append("%s: takes %s" % (where, a.type.spelling))
        if d.kind != K.CONSTRUCTOR and not allowed(d.result_type):
            refused.append("%s: gives %s" % (where, d.result_type.spelling))
        # pre( c ) expands to nothing, so it is past the declaration's extent: read the text to { or ;
        text = open(d.location.file.name).read()
        start = d.extent.start.offset
        stop = min([i for i in (text.find("{", start), text.find(";", start)) if i >= 0] or [len(text)])
        if re.search(r"\bpre\s*\(", text[start:stop]):
            refused.append("%s: has a pre (pre is only in imp)" % where)
        # THROWS( E, ... ) is noexcept( expr ) to libclang: read it from the text, like pre
        throws = re.search(r"\bTHROWS\s*\(([^)]*)\)", text[start:stop])
        if throws is None and d.exception_specification_kind not in (E.BASIC_NOEXCEPT, E.DYNAMIC_NONE):
            refused.append("%s: may throw, and declares nothing (noexcept, or THROWS( E, ... ))" % where)
        elif throws is not None:
            declared.append("%s: THROWS(%s)" % (where, throws.group(1).strip()))

root = sys.argv[1]
err = subprocess.run(["c++", "-xc++", "-E", "-v", "/dev/null"], capture_output=True, text=True).stderr
inc = err.split("#include <...> search starts here:")[1].split("End of search list.")[0].split()
tu = ci.Index.create().parse(root + "/strong/stats/domain.h", args=["-x", "c++", "-std=c++17", "-fparse-all-comments", "-I" + root] + ["-isystem" + d for d in inc])
refused, declared = [], []
check(tu.cursor, refused, root + "/", declared)
for t in declared:
    print("abi: " + t)
for r in refused:
    print("abi: " + r)
print("abi: %s" % ("REFUSED" if refused else "ok"))
