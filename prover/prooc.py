#!/usr/bin/env python3
"""
prooc -- a spike (2026-11-17): read a C++ class, refuse it if its boundary leaks, and write what
must be proven of it, for Lean.

It writes no C and nothing that ships.  For a class C in ordinary C++ it writes, into --out:

  CModel.lean   each method as a Lean function from the state and the arguments to the new state
                and the result, or `none` where the C++ would read or write outside an array; and
                the invariant, `Inv`, read from the class's own `bool invariant() const`
  COwed.lean    WHAT MUST BE PROVEN, as one statement, `C.Owed`: every method is safe (never `none`)
                from any state that satisfies the invariant, and leaves the invariant true.  It
                imports the model and nothing written by hand, so nothing written by hand can
                change what it says.  A proof of it is `C.Proof.owed` in CProof.lean, written by a
                person or an agent, and trusted for nothing: Audit.lean checks it (see there)
  CDiff.lean, C_diff.cpp   the model and the C++ driven by the same numbers, to compare what they print

THE BOUNDARY.  A class is a domain only if nothing outside it can reach its state, so that an
invariant proved of its methods is an invariant of the program.  The generator refuses what would
let state out: a field that is not private, a friend, a base, a pointer or a reference anywhere,
`this` as a value, the address of anything.  And what it cannot give an exact meaning: see refuse().

Usage:  python3 prover/prooc.py prover/model/Gauge.hpp -o prover/gen
"""

import argparse
import os
import sys

import clang.cindex as ci

from clang_edge import configure_libclang, probe, Unsupported   # noqa: E402
from cxxtypes import ABI_V4, OPTIONS, READ
import reader
from model import emit_model
from owed import emit_owed
from compare import (emit_diff_cpp, emit_diff_cpp_generic, emit_diff_lean, emit_diff_lean_generic,
                     emit_script)
from subject import PRE_FLAGS, file_scope, named_as, spaces_of, subject_text, with_pre


def main():
    ap = argparse.ArgumentParser(description="write what must be proven of a C++ class, for Lean")
    ap.add_argument("sources", nargs="+")
    ap.add_argument("--class", dest="klass", help="the one source is a file of another program: read this class of it, as it stands")
    ap.add_argument("--function", help="as --class, for a function that is not a method")
    ap.add_argument("--as", dest="as_name", help="with --class or --function: the name it is proved under, if not its own")
    ap.add_argument("--uses", action="append", default=[], metavar="FILE:CLASS",
                    help="with --class: a class its methods take as a parameter, read from its own file")
    ap.add_argument("--buffer", action="append", default=[], metavar="FILE:TYPE:DATA:LEN",
                    help="a type of the program's that is a buffer of bytes it owns: made from its length, DATA() "
                         "where its bytes are and LEN() their number (read by a person, and trusted)")
    ap.add_argument("--outside", action="append", default=[], metavar="NAME:WHAT:...",
                    help="a function outside the program, called by its contract: NAME:file:PATH, "
                         "NAME:reads|writes:PARAM:COUNT, NAME:gives:LO:HI (trusted: that it keeps it)")
    ap.add_argument("--defined", help="FILE: a source file where the class's methods are defined, outside it")
    ap.add_argument("--only", help="M1,M2,...: of a class that says no invariant, read these methods and no others "
                                    "(what is owed of them is then owed from any state)")
    ap.add_argument("--uses-option", action="append", default=[], metavar="CLASS:only:M1,M2|CLASS:defined:FILE",
                    help="what a class it uses is read with, as its own from/ file says")
    ap.add_argument("--includes", action="append", default=[], metavar="FILE",
                    help="a header of that program the class is written with, included whole before it: compiled, not read")
    ap.add_argument("--needs", action="append", default=[], metavar="FILE:NAME",
                    help="with --class: a name for a type or a number that it is written with, read from its own file")
    ap.add_argument("--declares", action="append", default=[], metavar="NAME:ends|throws",
                    help="that method or constructor may end the process, or throw: what is not declared is owed never to")
    ap.add_argument("--invariant-may-be-absent", action="store_true",
                    help="a class with no `bool invariant() const` claims nothing of its state (for a class that cannot be changed)")
    ap.add_argument("-o", "--out", default="prover/gen")
    ap.add_argument("--stands", help="WHY: the class is read where it stands in a program whose text is not shaped here, "
                                     "so a raw pointer in its ABI is said, not refused (REQUIREMENTS_v5 SHAPE-4)")
    ap.add_argument("--std", default="c++20")
    ap.add_argument("--steps", type=int, default=2000)
    args = ap.parse_args()

    OPTIONS["no_invariant"] = args.invariant_may_be_absent
    OPTIONS["only"] = set(args.only.split(",")) if args.only else None
    OPTIONS["defined"] = args.defined
    OPTIONS["stands"] = args.stands
    OPTIONS["includes"] = args.includes
    OPTIONS["of"] = {}
    for u in args.uses_option:
        cls, what, value = u.split(":", 2)
        if what == "needs":     # a name its own text is written with, as its own from/ file says: PATH:NAME
            OPTIONS["of"].setdefault(cls, {}).setdefault("needs", []).append(tuple(value.rsplit(":", 1)))
            continue
        OPTIONS["of"].setdefault(cls, {})[what] = set(value.split(",")) if what == "only" else value
    for o in args.outside:
        name, what, *rest = o.split(":")
        f = OPTIONS["outside"].setdefault(name, {"reads": [], "writes": [], "keeps": [], "gives": None, "file": None,
                                                 "index": len(OPTIONS["outside"])})
        if what == "file":
            f["file"] = ":".join(rest)
        elif what in ("reads", "writes") and len(rest) == 2:
            f[what].append((rest[0], rest[1]))
        elif what == "keeps" and len(rest) == 1:
            f["keeps"].append(rest[0])
        elif what == "gives" and len(rest) == 2:
            f["gives"] = (rest[0], rest[1])
        else:
            raise SystemExit("prooc: --outside %s: not NAME:file:PATH, NAME:reads|writes:PARAM:COUNT or NAME:gives:LO:HI" % o)
    for b in args.buffer:
        bpath, name, data, length = b.rsplit(":", 3)
        OPTIONS["buffers"][name] = (data, length)
        OPTIONS.setdefault("buffer_files", []).append((bpath, name))
    configure_libclang()
    index = ci.Index.create()
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    wanted = args.klass or args.function
    if wanted and (len(args.sources) != 1 or (args.klass and args.function)):
        raise Unsupported("--class or --function reads one thing of one file")
    written = []
    for path in args.sources:
        flags = ["-x", "c++", "-std=" + args.std, "-Wno-pragma-once-outside-header",
                 "-iquote" + os.path.dirname(os.path.abspath(path)),     # its own directory for "...": never for <...>, as a compiler has it (a program may have a header named as the system's is: time.h)
                 "-I" + os.path.join(os.path.dirname(os.path.abspath(__file__)), "model")] + builtin
        qual = None
        if wanted:
            text, lines, qual = subject_text(index, path, wanted, args.std, builtin, function=bool(args.function),
                                             uses=[tuple(u.rsplit(":", 1)) for u in args.uses],
                                             needs=[tuple(u.rsplit(":", 1)) for u in args.needs])
            name = (args.as_name or wanted) + ".subject.hpp"
            said = "%s, %s" % (wanted, lines)
            here = os.path.abspath(os.path.join(args.out, name))
            written.append((name, text))
        else:
            name = said = os.path.basename(path)
            here = os.path.abspath(path)
            text = open(path, encoding="utf-8").read()
        read = with_pre(index, here, text, flags)
        header = name
        if read is not None:        # what is read, where a method says pre(...): beside the text itself
            header = name.rsplit(".", 2 if wanted else 1)[0] + ".read.hpp"
            written.append((header, read))
        READ["text"] = (read or text).encode("utf-8")
        tu = index.parse(here, args=flags + PRE_FLAGS, unsaved_files=[(here, read or text)])
        fatal = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
        if fatal:
            for d in fatal:
                print("prooc: %s" % d, file=sys.stderr)
            return 1
        classes = file_scope(tu.cursor, here, "function" if args.function else bool(args.klass))
        if not classes:
            raise Unsupported("%s: no class at file scope" % path)
        if wanted:          # the classes it uses stand before it in the text: they are read as parameters' types
            classes = [c for c in classes if named_as(spaces_of(c), c.spelling, wanted)]
        for c in classes:
            k = reader.read(c)      # all that is refused is refused here: what follows writes
            k.declared = declared(k, args.declares) if (not wanted or c.spelling == wanted) else {}
            k.qual = qual or k.name
            if wanted and args.as_name:
                k.name = args.as_name       # the Lean names and the files; the C++ is written with k.qual
            written += [(k.name + "Model.lean", emit_model(k, said)),
                        (k.name + "Owed.lean", emit_owed(k, said)),
                        (k.name + "Diff.lean", emit_diff_lean_generic(k) if k.generic else emit_diff_lean(k)),
                        (k.name + "_diff.cpp", emit_diff_cpp_generic(k, header) if k.generic else emit_diff_cpp(k, header)),
                        (k.name + ".script", emit_script(k, args.steps))]
    os.makedirs(args.out, exist_ok=True)       # everything is read before anything is written
    for name, text in written:
        open(os.path.join(args.out, name), "w").write(text)
        print("prooc: %s/%s" % (args.out, name))
    return 0


def declared(k, said):
    """What may end the process or throw, by name, so that a declaration never says what is not so:
    each `THROWS( E, ... )` in a declaration (REQUIREMENTS_v5: there and nowhere else), and each
    NAME:ends of the class's own file of options; under STRONG_ABI=v4, NAME:throws there too, and a
    way in for code that is not proved (a `_checked` name, which tests with STRONG_CHECK) is
    declared by its name. What can and is not declared is owed never to."""
    out = {}
    for d in said:
        name, _, kind = d.rpartition(":")
        if kind == "throws" and not ABI_V4:
            raise Unsupported("declared: throws %s in a file of options: REQUIREMENTS_v5 declares a throw by "
                              "THROWS( E, ... ) in the declaration, and nowhere else" % name)
    throws = {m.name for m in k.methods + k.public + k.ctors + k.factories if getattr(m, "throws_said", None)}
    for d in list(said) + ["%s:throws" % n for n in sorted(throws)]:
        name, _, kind = d.rpartition(":")
        if kind not in ("ends", "throws"):
            raise Unsupported("declared: %s: not NAME:ends or NAME:throws" % d)
        ms = [m for m in k.public + k.methods if m.name == name] + [c for c in k.ctors + k.factories if c.name == name]
        if not ms:
            raise Unsupported("declared: %s %s, and %s has no method or constructor of that name" % (kind, name, k.name))
        if not any(getattr(m, kind, False) for m in ms):
            raise Unsupported("declared: %s %s, and nothing in it can (no %s): a declaration that says nothing is refused"
                              % (kind, name, "assert, exit or abort" if kind == "ends" else "throw"))
        out.setdefault(name, set()).add(kind)
    return out


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Unsupported as e:
        print("prooc: refused\n  %s" % e, file=sys.stderr)
        sys.exit(2)
