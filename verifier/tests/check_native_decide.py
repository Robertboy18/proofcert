#!/usr/bin/env python3
# Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

"""Textual gate of the native `PreReached` exception.

usage: python3 -I verifier/tests/check_native_decide.py [ROOT] [--allow FILE]
       python3 -I verifier/tests/check_native_decide.py --self-test

`SafeCompCert.Testing.PreReachedCheck` accepts a `CSem_fun_pre_reached` witness depending
on at most one axiom of the caller's explicit `nativePreReachedAxioms`, of the generated
name shape and of type `decide (<execution check> = true) = true`.  On the elaborated
environment alone a hand-written axiom can be given that name and that type, so this gate
supplies the textual half, in every Lean source under ROOT (default: the tree containing
this script, two directories up; `.lake` and `.git` excluded), outside comments and string
literals (the lexer of `licence/check_nosorry.py` beside this script, interpolated-string
holes lexed as code):

  * the tactic token `native_decide` occurs only in the witness modules listed in the
    allowlist, exactly the stated number of times in each (a missing allowlist, a missing
    module, a missing use and an extra use are all violations: the allowlist cannot go
    stale silently);
  * no `axiom` token anywhere, the witness modules included, so the usual spelling of a
    forged `<thm>._native.native_decide.ax_...` is rejected wherever it is declared, not
    only in the witness module;
  * a dotted name carrying a `native_decide` component (a reference to a generated axiom,
    as a provenance instance must write) only in a listed witness module, a
    `*Provenance.lean` module or a `tests/` directory, so a proof cannot quietly use the
    axiom of a witness: dependence is in any case decided by the axiom checks, which keep
    every other statement and witness standard-only;
  * no other usual native spelling anywhere: a `nativeDecide`, `ofReduceBool`,
    `ofReduceNat`, `reduceBool` or `reduceNat` name component, and the decision option
    `native` (`decide +native`, `native := true`, also spelt with quoted identifiers).
    The counted tactic is the only spelling a listed witness may use.

The allowlist (default: `native_decide_allow.txt` beside this script; `--allow FILE` for a
standalone project, whose `check.sh` passes its own file at the project root) has one
witness module per line, `<path relative to ROOT> <exact number of uses>`, with blank
lines and `#` comments; it may list no module at all.  Example:

    Foo/ReachedChain.lean 1

Adding a native witness is one reviewed line there, next to the exact axiom named in
`nativePreReachedAxioms` by the provenance instance.  Comments and strings may name the
tactic and the axioms freely, in checkers included: the checker compares name components
as strings, so it holds no tactic token.  Limits, those of every textual guard: a name
assembled from strings, a macro or meta program that elaborates the tactic without these
tokens, and environment writes without the forbidden spellings pass this gate.  What they
would produce is still an axiom of the environment, seen by `AxiomCheck` (two traversals)
wherever a checked statement or witness depends on it, and admissible only through the
explicit list, the name shape and the literal type; the kernel replay checks the
declarations.  Needs only python3, no build.
"""
import bisect
import importlib.util
import os
import re
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.normpath(os.path.join(HERE, '..', '..'))

DEFAULT_ALLOW = os.path.join(HERE, 'native_decide_allow.txt')

# The lexer ships beside this gate (`licence/check_nosorry.py` in this tree and in an
# exported tree alike); a flat copy of the two scripts also works.
_LEXER = next((q for q in (os.path.join(HERE, 'licence', 'check_nosorry.py'),
                           os.path.join(HERE, 'check_nosorry.py')) if os.path.isfile(q)), None)
if _LEXER is None:
    sys.exit('check_native_decide: check_nosorry.py not found beside %s' % __file__)
sys.dont_write_bytecode = True  # no __pycache__ in the checked tree (an export's manifest refuses it)
_spec = importlib.util.spec_from_file_location('check_nosorry', _LEXER)
_nosorry = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_nosorry)
lex = _nosorry.lex

QUICK = ('native', 'axiom', 'ReduceBool', 'ReduceNat', 'reduceBool', 'reduceNat')
META = {'nativeDecide', 'ofReduceBool', 'ofReduceNat', 'reduceBool', 'reduceNat'}

def read_allow(path):
    """(modules, violations) of an allowlist: `<path relative to ROOT> <count>` per line,
    blank lines and `#` comments (whole-line or trailing) ignored; no module at all is a
    valid list.  A missing file, a malformed line, a path that is not a plain relative
    `.lean` path under ROOT, a count that is not a positive integer and a module listed
    twice are violations, never silently dropped entries."""
    if not os.path.isfile(path):
        return {}, ['%s: native-decide allowlist is missing' % path]
    modules, errs = {}, []
    for n, line in enumerate(open(path, encoding='utf-8'), 1):
        body = line.split('#', 1)[0].strip()
        if not body:
            continue
        fields = body.split()
        where = '%s:%d' % (path, n)
        if len(fields) != 2:
            errs.append('%s: expected `<path relative to ROOT> <count>`, got %r' % (where, body))
            continue
        rel, count = fields
        if (not rel.endswith('.lean') or rel.startswith('/') or '\\' in rel
                or any(c in ('', '.', '..') for c in rel.split('/'))):
            errs.append('%s: %r is not a plain relative .lean path under ROOT' % (where, rel))
        elif not re.fullmatch(r'[1-9][0-9]*', count):
            errs.append('%s: %r is not a positive number of uses' % (where, count))
        elif rel in modules:
            errs.append('%s: %s is listed more than once' % (where, rel))
        else:
            modules[rel] = int(count)
    return modules, errs


def lean_files(root):
    out = []
    for d, ds, fs in os.walk(root):
        ds[:] = sorted(x for x in ds if x not in ('.lake', '.git'))
        out += [os.path.join(d, f) for f in sorted(fs) if f.endswith('.lean')]
    return out


def reference_allowed(rel, modules):
    """May a dotted generated-axiom name be written in `rel`?"""
    parts = rel.split(os.sep)
    return (rel in modules or 'tests' in parts[:-1]
            or parts[-1].endswith('Provenance.lean'))


def check(root, modules):
    """(violations, number of Lean files scanned) for the tree at `root`, the listed
    witness modules `modules` (path -> exact number of uses) being the only ones allowed
    the tactic."""
    errs, counts = [], {}
    files = lean_files(root)
    for path in files:
        rel = os.path.relpath(path, root)
        text = open(path, encoding='utf-8', errors='replace').read()
        if not any(q in text for q in QUICK):
            continue
        starts = [0] + [k + 1 for k, ch in enumerate(text) if ch == '\n']
        toks = lex(text)
        for k, (pos, tok) in enumerate(toks):
            ln = bisect.bisect_right(starts, pos)
            where = '%s:%d' % (rel, ln)
            if tok == 'axiom':
                errs.append('%s: `axiom` declaration token (none is allowed in a Lean '
                            'source, witness modules included)' % where)
                continue
            parts = [c.strip('«»') for c in tok.split('.')]
            name = '.'.join(parts)
            if parts == ['native'] and ((k > 0 and toks[k - 1][1] == '+')
                                         or [t for _, t in toks[k + 1:k + 3]] == [':', '=']):
                errs.append('%s: the decision option `native` (a listed witness uses the '
                            'counted tactic only)' % where)
                continue
            if META & set(parts):
                errs.append('%s: meta-level native decision `%s`' % (where, tok))
            elif name == 'native_decide':
                counts[rel] = counts.get(rel, 0) + 1
                if rel not in modules:
                    errs.append('%s: `native_decide` outside the witness modules of '
                                'the allowlist' % where)
            elif 'native_decide' in parts and not reference_allowed(rel, modules):
                errs.append('%s: reference `%s` to a native axiom outside a witness module, '
                            'a provenance instance and the tests' % (where, tok))
    for rel, want in sorted(modules.items()):
        if not os.path.isfile(os.path.join(root, rel)):
            errs.append('%s: listed native witness module is missing' % rel)
        elif counts.get(rel, 0) != want:
            errs.append('%s: %d `native_decide` uses, the allowlist of '
                        'tests/check_native_decide.py states %d'
                        % (rel, counts.get(rel, 0), want))
    return errs, len(files)


def self_test():
    witness = 'verifier/SafeCompCert/W/ReachedChain.lean'
    modules = {witness: 1}
    good = {
        witness: '/- native_decide, axiom: a comment -/\n'
                 'theorem c : b = true := by native_decide\n',
        'verifier/SafeCompCert/Testing/WProvenance.lean':
            'def cfg := [`W.c._native.native_decide.ax_1_1]\n',
        'verifier/SafeCompCert/Testing/PreReachedCheck.lean':
            '/-- no native_decide, no axiom -/\ndef s : String := "native_decide axiom"\n'
            'def t : Bool := mid == "native_decide"\n',
        'verifier/SafeCompCert/Proof.lean': 'theorem t : True := trivial -- axiom\n',
    }
    cases = [
        ('the listed witness, comments and strings, an instance reference', {}, 0),
        ('the tactic in a proof module',
         {'verifier/SafeCompCert/Proof.lean': 'theorem t : b = true := by native_decide\n'}, 1),
        ('the tactic in a test',
         {'verifier/tests/T.lean': 'theorem t : b = true := by native_decide\n'}, 1),
        ('a hand-written axiom in the witness module',
         {witness: good[witness] + 'axiom f._native.native_decide.ax_1_1 : False\n'}, 1),
        ('a hand-written axiom in another module',
         {'verifier/SafeCompCert/Other.lean': 'axiom f._native.native_decide.ax_1_1 : False\n'},
         2),  # the axiom token and the native reference
        ('a second use in the witness module',
         {witness: good[witness] + 'theorem d : b = true := by native_decide\n'}, 1),
        ('no use in the witness module', {witness: 'theorem c : True := trivial\n'}, 1),
        ('a proof using the generated axiom',
         {'verifier/SafeCompCert/Proof.lean':
          'theorem t := W.c._native.native_decide.ax_1_1\n'}, 1),
        ('a meta-level spelling',
         {'verifier/SafeCompCert/Proof.lean': 'def t := Lean.Elab.Tactic.nativeDecide\n'}, 1),
        ('ofReduceBool',
         {'verifier/SafeCompCert/Proof.lean': 'def t := Lean.ofReduceBool\n'}, 1),
        ('the tactic in an interpolation hole',
         {'verifier/SafeCompCert/Proof.lean': 'def s := s!"{(native_decide)}"\n'}, 1),
        ('decide +native in the witness module',
         {witness: good[witness] + 'theorem d : b = true := by decide +native\n'}, 1),
        ('the native decision option in a configuration',
         {'verifier/SafeCompCert/Proof.lean':
          'theorem t : b = true := by decide (config := { native := true })\n'}, 1),
        ('a quoted meta-level spelling',
         {'verifier/SafeCompCert/Proof.lean': 'def t := Lean.«ofReduceBool»\n'}, 1),
        ('ofReduceNat',
         {'verifier/SafeCompCert/Proof.lean': 'def t := Lean.ofReduceNat\n'}, 1),
    ]
    ok = True
    for label, extra, want in cases:
        with tempfile.TemporaryDirectory() as root:
            for rel, text in {**good, **extra}.items():
                p = os.path.join(root, rel)
                os.makedirs(os.path.dirname(p), exist_ok=True)
                open(p, 'w', encoding='utf-8').write(text)
            errs, _ = check(root, modules)
        case_ok = len(errs) == want
        print(('native-decide self-test ok: ' if case_ok
               else 'NATIVE-DECIDE SELF-TEST FAILED: ') + label +
              ('' if case_ok else ' (got %s, want %d violations)' % (errs, want)))
        ok = ok and case_ok
    with tempfile.TemporaryDirectory() as root:  # a missing listed module
        errs, _ = check(root, modules)
    case_ok = len(errs) == 1 and 'missing' in errs[0]
    print(('native-decide self-test ok: ' if case_ok else 'NATIVE-DECIDE SELF-TEST FAILED: ')
          + 'a missing listed witness module')
    ok = ok and case_ok
    def scenario(label, files, allow, want):
        nonlocal ok
        with tempfile.TemporaryDirectory() as root:
            for rel, text in files.items():
                q = os.path.join(root, rel)
                os.makedirs(os.path.dirname(q), exist_ok=True)
                open(q, 'w', encoding='utf-8').write(text)
            apath = os.path.join(root, 'native_decide_allow.txt')
            if allow is not None:
                open(apath, 'w', encoding='utf-8').write(allow)
            mods, errs = read_allow(apath)
            found, _ = check(root, mods)
            errs = errs + found
        good_case = len(errs) == want
        print(('native-decide self-test ok: ' if good_case
               else 'NATIVE-DECIDE SELF-TEST FAILED: ') + label +
              ('' if good_case else ' (got %s, want %d violations)' % (errs, want)))
        ok = ok and good_case
    clean = {'Foo/Proof.lean': 'theorem t : True := trivial\n'}
    scenario('an empty allowlist (comments only) and no native witness', clean,
             '# no native witness\n\n', 0)
    scenario('an empty allowlist rejects the tactic',
             {'Foo/Reached.lean': 'theorem c : b = true := by native_decide\n'}, '# none\n', 1)
    scenario('a standalone project: listed witness, provenance and test references',
             {'Foo/ReachedChain.lean': 'theorem c : b = true := by native_decide\n',
              'Foo/FooProvenance.lean': 'def cfg := [`Foo.c._native.native_decide.ax_1_1]\n',
              'tests/T.lean': 'def cfg := [`Foo.c._native.native_decide.ax_1_1]\n',
              **clean},
             '# one chain Boolean\nFoo/ReachedChain.lean 1  # reviewed\n', 0)
    scenario('a forged axiom in a standalone project',
             {'Foo/ReachedChain.lean': 'axiom c._native.native_decide.ax_1_1 : False\n'},
             'Foo/ReachedChain.lean 1\n', 2)  # the axiom token and the missing use
    scenario('a stale allowlist entry (module gone)', clean, 'Foo/Gone.lean 1\n', 1)
    scenario('a missing allowlist', clean, None, 1)
    for label, allow in (('a malformed allowlist line', 'Foo/Proof.lean\n'),
                         ('a zero count', 'Foo/Proof.lean 0\n'),
                         ('an absolute path', '/Foo/Proof.lean 1\n'),
                         ('a path escaping ROOT', '../Proof.lean 1\n'),
                         ('a non-Lean path', 'Foo/Proof.txt 1\n'),
                         ('a module listed twice', 'Foo/Proof.lean 1\nFoo/Proof.lean 1\n')):
        # the duplicate also leaves one listed module without its use
        scenario(label, clean, allow, 2 if 'twice' in label else 1)
    print('native-decide self-test: %s' % ('PASS' if ok else 'FAIL'))
    return ok


def main(argv):
    if argv == ['--self-test']:
        return 0 if self_test() else 1
    root, allow, rest = None, DEFAULT_ALLOW, list(argv)
    while rest:
        a = rest.pop(0)
        if a == '--allow' and rest:
            allow = os.path.abspath(rest.pop(0))
        elif not a.startswith('-') and root is None:
            root = os.path.abspath(a)
        else:
            sys.exit(__doc__)
    root = root or REPO
    if not os.path.isdir(root):
        print('NATIVE DECIDE VIOLATION: %s: no such directory' % root)
        return 1
    modules, errs = read_allow(allow)
    found, n = check(root, modules)
    errs = errs + found
    for e in errs:
        print('NATIVE DECIDE VIOLATION: %s' % e)
    if not errs:
        print('check_native_decide: OK (%d Lean files scanned under %s; allowlist %s: %s)'
              % (n, root, allow, modules or 'no native witness module'))
    return 1 if errs else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
