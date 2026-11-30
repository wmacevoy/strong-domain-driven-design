#!/usr/bin/env python3
"""
lint -- what a proof takes as given of the program around it, looked for in the program.

A class is proved alone: its methods, one at a time, each from a state that keeps the invariant.
That is the whole of what is owed only if the rest of the program lets it be: if nothing else
reaches the object's bytes, if what a method is handed is not also something else it is handed,
and if nothing else runs while it does. A proof cannot say these; they are of the program, not of
the class. This looks for each, in every file, before anything is proved:

    SUBJECT=dir STRONG=rel [INCLUDE=dir:dir...] [STD=gnu++20] python3 lint.py

SUBJECT is the program's directory, STRONG the directory under it where what is proved stands
(ingress.py holds that to be so), INCLUDE where else its `#include`s are found.

  one name   At a call of anything declared under SUBJECT, what may be written by reference or
             by pointer has one name: no argument the call may write through (or the object of
             a method that is not const) is one thing with another argument or the object, or a
             part of it. Arguments only read may be one thing. At a call of what is proved, an
             argument that is not a name, beside anything the call may write, is refused: the
             caller hands a name, a copy where it may be the same. Refused in code that is proved
             and in code that is not; at a call of the system's (INCLUDE's), said, not refused.
  one owner  An object is used by one thread at a time, and objects apart by as many threads as
             is useful. That holds if no two objects share state that is written: so there is no
             global, no static in a function and no static member that can be written, but one
             that is each thread's own (`thread_local`) or made for many threads (`std::atomic`).
             Refused of what is under STRONG. Of anything else each one is said; and where there
             is one, starting a thread (std::thread, std::jthread, std::async, pthread_create)
             is refused. Where a thread is started and there is none, each start is said: that
             what it is handed is its alone is read by a person. A signal handler that is a
             function is said, each one: it runs between any two steps of its thread.
  own bytes  Outside STRONG, a value of a class declared under STRONG is reached by its methods
             and by copying it whole, and no other way: its address is not taken, a pointer or
             reference to it is not cast, and it is not a member of a union. So its fields are
             changed by its own methods and by nothing else. Refused otherwise.

  a window   A window (a class of STRONG's subarray.h: some elements, by where the first is and
             how many) expects that its elements are there and stay. So it does not outlive what
             it was made from: it is a local or a parameter, never a field, never a global or a
             static, never what a function gives back. And while one that has a name is in scope,
             what it was made from is not changed: not assigned to, not the object of a method
             that is not const, not handed to what may write it. Refused otherwise. Outside
             STRONG nothing of a window is called (it is made, and handed over), and each place
             one is made there is said: that its elements are there is that code's to keep.
  nothing    No method gives back a pointer or a reference to its own object's state, or a view
  leaves     or an iterator into it: what a class keeps is reached through its methods, while
             they run, and not after. Refused of a class under STRONG; said, each one, of any
             other class (`return *this;` is not one: the caller had the object already).
  a context  What a function needs and is not handed (retain.hpp: `retain<T> as( &thing );` in a
             frame, `recall<T>()` in what that frame calls) is a parameter that is not written.
             So a function that recalls a T needs one retained, and so does whatever calls it,
             up to a function that retains one before the call. `main` is refused if the need
             reaches it. A function it reaches that nothing of this program calls is said: it is
             entered from outside (a callback, a hook), and that a T is retained there is that
             caller's to keep. And a context stays what a parameter is: a retain is a local,
             never a field, a global or a static; what is recalled is not kept (no pointer or
             reference to it in a field, a global or a static), not pointed elsewhere
             (`recall<T>() = ...`), and the other frames' are not walked (`retain<T>::begin()`);
             what is retained is not also handed by reference to what recalls it (one thing, two
             names); and nothing under STRONG retains or recalls: what is proved is handed what
             it needs. Refused otherwise.
  a domain   With DOMAINS (a map, rules/a_domain.py says its form): another domain is used only
             by what its ABI headers declare, and included only by them; an ABI header names no
             type of its own domain's inside; every file is of one domain. Refused otherwise.

It reads what is written at the call (SE1/U4, chosen), by Clang's library. So it does not see
  - one thing reached by two names (two pointers that were made equal somewhere else);
  - an argument that is not a name (a sum, a call's pointer result): at a call of what is proved,
    beside anything the call may write, it is refused; the caller hands a name;
  - bytes written over a struct that has a proved value in it (memset of the struct whole);
  - a reference into a container that is then made to grow (but for a window with a name);
  - a window made from a pointer: what the pointer points into is not followed;
  - state that leaves by a local reference, or by a parameter that is written through;
  - a call through a pointer to a function, a `std::function` or a virtual method: what it needs retained is not followed.
A file it cannot read whole is refused, and named: nothing is said of what was not read.
Exit 1 if anything is refused.

Each file Clang reads (a source, or a header no source brings in) is read as it was last time, from
LINT_CACHE (a directory; the prover's build/lint if unset; `off`, not at all), if nothing it rests
on has changed (each file by where it is under LINT_ROOT, SUBJECT if unset, so that a copy of the
program elsewhere, as a check of a commit makes, reads what another copy read): the lint's own files, the words Clang is given, the map of domains, every file it
included, word for word, and which files under SUBJECT have the name of one it included (so that a
header made since, found first, is not missed). What each rule found in it is kept, and put
together with the others' as one reading of them all would have: what two files find of a header
both include is said once.
"""
import copy
import hashlib
import os
import pickle
import sys

import clang.cindex as ci
from clang.cindex import CursorKind as K

from clang_edge import configure_libclang, probe   # noqa: E402
from rules.a_context import AContext
from rules.a_domain import ADomain
from rules.a_window import AWindow
from rules.names import CASTS, FUNCTIONS, Program, plain, real
from rules.nothing_leaves import NothingLeaves
from rules.one_name import OneName
from rules.one_owner import OneOwner
from rules.own_bytes import OwnBytes

SOURCES = (".cc", ".cpp")
HEADERS = (".h", ".hpp")
ONCE = (K.CALL_EXPR, K.UNARY_OPERATOR, K.UNION_DECL) + CASTS      # kinds a header parsed twice shows twice

# What is said, in the order it is printed: (name a rule gives it, title).
SAID = (("made", "window%s made by code that is not proved (that its elements are there, and stay, is that code's to keep)"),
        ("leaves", "method%s of a class that is not proved that give back what is of their own object"),
        ("pairs", "pair%s of arguments that are one thing, in calls of what is not this program's"),
        ("shared", "thing%s that can be written and shared by every object and thread (so no thread may be started)"),
        ("outside", "function%s nothing of this program calls that need a context retained (each is entered from outside: that one is retained there is assumed)"),
        ("threads", "thread%s started (that what each is handed is its alone is read by a person)"),
        ("handlers", "signal handler%s (each runs between any two steps: that it touches nothing proved is read by a person)"),
        ("crossings", "crossing%s into another domain's inside that the map allows until it goes (DOMAINS: allow)"))


def canon(x):
    """X as something that can be compared and hashed: what a finding is, not how it is held."""
    if isinstance(x, (set, frozenset)):
        return frozenset(canon(y) for y in x)
    if isinstance(x, (list, tuple)):
        return tuple(canon(y) for y in x)
    if isinstance(x, dict):
        return tuple(sorted((canon(k), canon(v)) for k, v in x.items()))
    return x


def merge(rule, state):
    """What a file's walk found (STATE of a fresh copy of RULE), added to RULE: as if one walk read
    it after the files before. A finding a file before found already is not found again (it is of
    a header they share); a key the files before gave a value keeps it."""
    for name in rule.STATE:
        have, more = getattr(rule, name), state[name]
        if isinstance(have, list):
            old = {canon(x) for x in have}
            have.extend(x for x in more if canon(x) not in old)
        elif isinstance(have, set):
            have |= more
        elif isinstance(have, dict):
            for k, v in more.items():
                if k not in have:
                    have[k] = v
                elif isinstance(have[k], set):
                    have[k] |= v
                elif isinstance(have[k], dict):
                    for k2, v2 in v.items():
                        have[k].setdefault(k2, v2)
        else:
            raise TypeError("lint: %s.%s cannot be put together" % (type(rule).__name__, name))


def fresh(rule):
    """A copy of RULE that has found nothing: what a file's walk adds is then its STATE."""
    r = copy.copy(rule)
    for name in rule.STATE:
        setattr(r, name, type(getattr(rule, name))())
    return r


class Cache:
    """What each file Clang read found, kept by what it rests on (see the head of this file)."""

    def __init__(self, where, fixed, subject, root):
        self.where = None if where == "off" else where
        self.fixed = fixed          # the lint's files, Clang's words, the map: a digest
        self.root = real(root) + os.sep
        self.sums = {}              # path: digest of its bytes, this run
        self.names = {}             # a file's name: the files under SUBJECT of that name
        for root, _, files in os.walk(subject):
            for f in files:
                self.names.setdefault(f, []).append(os.path.join(root, f))
        self.hits = self.misses = 0
        if self.where:
            os.makedirs(self.where, exist_ok=True)

    def sum(self, path):
        if path not in self.sums:
            try:
                self.sums[path] = hashlib.sha256(open(path, "rb").read()).hexdigest()
            except OSError:
                self.sums[path] = None
        return self.sums[path]

    def short(self, path):
        """PATH as it is kept: under the root, from it."""
        return path[len(self.root):] if path.startswith(self.root) else path

    def long(self, path):
        return path if os.path.isabs(path) else self.root + path

    def file(self, path):
        return os.path.join(self.where, hashlib.sha256((self.fixed + self.short(path)).encode()).hexdigest() + ".pickle")      # (a lint, or words, of their own: their own entries)

    def rests(self, path, includes):
        """What a reading of PATH rests on, but the lint and its words."""
        files = [path] + includes
        named = sorted({self.short(p) for f in files for p in self.names.get(os.path.basename(f), [])})
        return [(self.short(f), self.sum(f)) for f in files], named

    def get(self, path):
        if not self.where or not os.path.exists(self.file(path)):
            self.misses += 1
            return None
        try:
            kept = pickle.load(open(self.file(path), "rb"))
        except Exception:
            kept = None
        if kept:
            kept["includes"] = [self.long(p) for p in kept["includes"]]
        if not kept or kept["fixed"] != self.fixed or (kept["sums"], kept["named"]) != self.rests(path, kept["includes"]):
            self.misses += 1
            return None
        self.hits += 1
        return kept

    def put(self, path, includes, states, unread):
        if not self.where:
            return
        sums, named = self.rests(path, includes)
        tmp = self.file(path) + ".%d" % os.getpid()
        pickle.dump({"fixed": self.fixed, "includes": [self.short(p) for p in includes], "sums": sums, "named": named,
                     "states": states, "unread": unread}, open(tmp, "wb"))
        os.replace(tmp, self.file(path))


class Walk:
    """One walk of a tree: each cursor goes to each rule that sees cursors, each call to each that sees calls."""

    def __init__(self, program, seeing, calling, scoped):
        self.program = program
        self.seeing = seeing            # rules with see( cursor, path )
        self.calling = calling          # rules with see_call( cursor )
        self.scoped = scoped            # rules with enter( function ) and leave( function )
        self.seen = set()               # so that a header parsed twice is judged once

    def visit(self, c):
        f = c.location.file
        entered = False
        if f is not None:
            path = real(f.name)
            if not path.startswith(self.program.subject_dir):
                return                                              # the system's, and INCLUDE's: not this program
            if c.kind in ONCE:
                key = (path, c.location.line, c.location.column, c.extent.end.offset, c.kind.value)      # (a call in a call begins where it does)
                if key in self.seen:
                    return
                self.seen.add(key)
            if c.kind == K.CALL_EXPR:
                for rule in self.calling:
                    rule.see_call(c)
            if c.kind in FUNCTIONS and c.is_definition():
                for rule in self.scoped:
                    rule.enter(c)
                entered = True
            for rule in self.seeing:
                rule.see(c, path)
        for ch in c.get_children():
            self.visit(ch)
        if entered:
            for rule in self.scoped:
                rule.leave(c)


def main():
    subject, strong = os.environ.get("SUBJECT"), os.environ.get("STRONG")
    if not subject or not strong:
        sys.exit("lint: set SUBJECT, and STRONG (the directory under it where what is proved stands)")
    program = Program(subject, strong)

    one_name, one_owner, own_bytes = OneName(program), OneOwner(program), OwnBytes(program)
    a_window, nothing_leaves, a_context = AWindow(program), NothingLeaves(program), AContext(program)
    rules = [one_name, one_owner, a_window, nothing_leaves, own_bytes, a_context]
    seeing = [one_owner, a_window, nothing_leaves, own_bytes, a_context]
    a_domain = None
    if os.environ.get("DOMAINS"):
        a_domain = ADomain(program, os.path.join(program.subject, os.environ["DOMAINS"]))
        rules.append(a_domain)
        seeing.append(a_domain)
    calling, scoped = [one_name, a_window, a_context], [a_context]
    # RULES="a domain": that rule alone, for code that is held to its domains and to nothing else of this lint's
    # (code that is not proved, and not written to the lint's other rules)
    only = os.environ.get("RULES")
    if only:
        if only != "a domain" or a_domain is None:
            sys.exit("lint: cannot start: RULES may say only \"a domain\", with DOMAINS set")
        rules, seeing, calling, scoped = [a_domain], [a_domain], [], []
    configure_libclang()
    index = ci.Index.create()
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    flags = ["-x", "c++", "-std=" + os.environ.get("STD", "gnu++20"), "-Wno-everything", "-I" + program.subject]
    flags += ["-I" + d for d in os.environ.get("INCLUDE", "").split(":") if d] + builtin
    flags += os.environ.get("FLAGS", "").split()     # words for Clang, as a build has them (-D, -U): which code is read

    here = os.path.dirname(os.path.abspath(__file__))
    fixed = hashlib.sha256()
    for f in sorted([os.path.join(here, "lint.py"), os.path.join(here, "clang_edge.py")]
                    + [os.path.join(here, "rules", x) for x in os.listdir(os.path.join(here, "rules")) if x.endswith(".py")]):
        fixed.update(open(f, "rb").read())
    root = real(os.environ.get("LINT_ROOT") or program.subject)
    def under(word):        # a word for Clang, or a path, as it is wherever the root is
        return word.replace(root + os.sep, "<root>/").replace(root, "<root>")
    fixed.update(repr(([under(w) for w in flags], under(program.subject), program.strong_name, only, ci.conf.get_filename())).encode())
    if a_domain is not None:
        fixed.update(open(os.path.join(program.subject, os.environ["DOMAINS"]), "rb").read())
    cache = Cache(os.environ.get("LINT_CACHE") or os.path.join(here, "build", "lint"), fixed.hexdigest(), program.subject, root)

    # one owner: threads and signal handlers by the words, in every file
    files = []
    for root, _, names in sorted(os.walk(program.subject)):
        for f in sorted(names):
            if f.endswith(SOURCES + HEADERS):
                path = real(os.path.join(root, f))
                files.append(path)
                if not only:
                    one_owner.see_text(path, plain(open(path, encoding="utf-8", errors="replace").read()))

    # by Clang's reading. Each source, then each header no source brought in: each walked by rules
    # that have found nothing, and what they found put with what the files before found.
    walked = rules
    unread, reached = [], set()
    for path in [p for p in files if p.endswith(SOURCES)] + [p for p in files if p.endswith(HEADERS)]:
        if path in reached:
            continue
        kept = cache.get(path)
        if kept is None:
            mine = {id(r): fresh(r) for r in walked}
            walk = Walk(program, seeing=[mine[id(r)] for r in seeing], calling=[mine[id(r)] for r in calling],
                        scoped=[mine[id(r)] for r in scoped])
            tu = index.parse(path, args=flags)
            errors = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
            includes = list(dict.fromkeys(real(inc.include.name) for inc in tu.get_includes()))
            walk.visit(tu.cursor)
            kept = {"includes": includes, "unread": "%s: %s" % (os.path.relpath(path, program.subject), errors[0].spelling) if errors else None,
                    "states": [{n: getattr(mine[id(r)], n) for n in r.STATE} for r in walked]}
            cache.put(path, includes, kept["states"], kept["unread"])
        if kept["unread"]:
            unread.append(kept["unread"])
        reached.add(path)
        reached.update(kept["includes"])
        for r, state in zip(walked, kept["states"]):
            merge(r, state)

    if a_domain is not None:
        a_domain.check_files(files, [d for d in os.environ.get("INCLUDE", "").split(":") if d])
    refused, said = [], {}
    for rule in rules:
        r, s = rule.found()
        refused += r
        said.update(s)

    if cache.where:
        print("lint: cache: %d of %d files as they were read before (%s)" % (cache.hits, cache.hits + cache.misses, cache.where), file=sys.stderr)
    for r in unread:
        print("lint: could not be read whole (set INCLUDE to where its #includes are): %s" % r)
    for r in sorted(set(refused)):
        print("lint: " + r)
    if unread or refused:
        print("lint: REFUSED: %d. What is proved is proved alone; this is what lets it be." % (len(unread) + len(set(refused))))
        sys.exit(1)
    if only:
        print("lint: ok: %d files, by the rule a domain alone (RULES): each domain is used by another only through its ABI"
              % len(files))
    else:
        print("lint: ok: %d files, %d calls, %d of them of what is under %s/: what a call may write has no second name at it, "
              "no thread is started beside state all share, and nothing outside reaches a proved value's bytes"
              % (len(files), one_name.calls, one_name.proved_calls, program.strong_name))
    for name, title in SAID:
        lines = said.get(name, [])
        if lines:
            print("lint: %d %s:" % (len(lines), title % ("" if len(lines) == 1 else "s")))
            for x in lines:
                print("    " + x.replace("\n    ", "  |  ")[:200])


if __name__ == "__main__":
    main()
