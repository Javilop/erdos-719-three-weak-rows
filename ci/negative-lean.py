"""Check twelve signatures and twelve targeted changes with Lean."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

ci = Path(__file__).resolve().parent
formal = ci.parent / "formal"
positive = (ci / "positive.lean.in").read_text()
negative = (ci / "negative.lean.in").read_text()
edits = [
    ('two saved faces', '    Saves M F 2 :=\n  p.done g', '    Saves M F 3 :=\n  p.done g'),
    ('orientation', '    Orderly R G tip :=', '    Orderly G R tip :='),
    ('double saving', '    Saves M F 2 :=\n  p.top_double q', '    Saves M F 3 :=\n  p.top_double q'),
    ('two removed rows', '    AllTops (remains R {V,W}) (backroom G {V,W}) tip :=', '    AllTops (remains R {V,W}) (backroom G {W}) tip :='),
    ('fixed mark', '    a ∈ marks M F U :=', '    a ∉ marks M F U :='),
    ('singleton saving', '    Saves M F 2 :=\n  p.singleton_double e', '    Saves M F 3 :=\n  p.singleton_double e'),
    ('surplus of three', '      C.card + 3 ≤ 3 * M.card + (weakRows F M).card :=', '      C.card + 4 ≤ 3 * M.card + (weakRows F M).card :='),
    ('offset in the cardinal bound', '      C.card ≤ 3 * M.card + ((weakRows F M).card - 3) :=', '      C.card ≤ 3 * M.card + ((weakRows F M).card - 4) :='),
    ('equality range', '(m : Data M F) (e : (poor M F).card ≤ 2) :', '(m : Data M F) (e : (poor M F).card ≤ 3) :'),
    ('number of weak rows', '(u : ∀ T ∈ F, T.card = 4) (m : Largest F M) (q : (weakRows F M).card ≤ 3) :', '(u : ∀ T ∈ F, T.card = 4) (m : Largest F M) (q : (weakRows F M).card ≤ 4) :'),
    ('strictness of extremal bound', '    D.card ≤ Hypergraph.cliqueExtremalNumber n 3 4 :=', '    D.card < Hypergraph.cliqueExtremalNumber n 3 4 :='),
    ('range of the official corollary', '    r = 3 → (∃ M, Largest (simplices H r) M ∧ (weakRows (simplices H r) M).card ≤ 3) →', '    r = 3 → (∃ M, Largest (simplices H r) M ∧ (weakRows (simplices H r) M).card ≤ 4) →'),
]
want = positive
for label, a, b in edits:
    if want.count(a) != 1:
        raise ValueError(f"Signature changed for {label}.")
    want = want.replace(a, b)
if want != negative:
    raise ValueError("Unexpected edit in negative tests.")

with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Signature.lean"
    for txt, changed in [(positive, False), (negative, True)]:
        file.write_text(txt)
        args = ["lake", "env", "lean", "-j1", "-M4096", "-DwarningAsError=true",
                str(file.relative_to(formal))]
        test = sp.run(args, cwd=formal, text=True, capture_output=True)
        log = test.stdout + test.stderr
        if not changed:
            if test.returncode != 0 or log.strip():
                raise RuntimeError(log)
            print("Accepted twelve unchanged signatures.", flush=True)
            continue
        if test.returncode != 1 or any(term in log.lower() for term in
                ["unknown module", "unknown identifier", "unexpected token",
                 "unexpected end", "invalid field", "maximum recursion",
                 "maximum number of heartbeats", "out of memory"]):
            raise RuntimeError(log)
        errors = re.findall(r"Signature.lean:(\d+):\d+: error: (.*)", log)
        if [int(n) for n, _ in errors] != [15, 20, 25, 30, 35, 40, 46, 52, 57, 62, 69, 77]:
            raise RuntimeError(log)
        for (line, reason), (label, _, _) in zip(errors, edits):
            if "type mismatch" not in reason.lower():
                raise RuntimeError(log)
            print(f"Rejected edit to {label} at line {line}. {reason}", flush=True)
