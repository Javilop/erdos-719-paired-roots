"""Check six matching signatures and six targeted changes with Lean."""
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory

ci = Path(__file__).resolve().parent
formal = ci.parent / "formal"
positive = (ci / "positive.lean.in").read_text()
negative = (ci / "negative.lean.in").read_text()
edits = [
    ("number of branches", "bound : Z.card ≤ 2", "bound : Z.card ≤ 3"),
    ("edges at three branches", "Z).card ≤ 1", "Z).card ≤ 2"),
    ("denominator", "Z.card/4", "Z.card/5"),
    ("cost of X", "X.card + (Y.card + Z.card)/2", "(X.card + Y.card + Z.card)/2"),
    ("second matching", "j : Light.Match E Q", "j : Light.Match E P"),
    ("strict inequality", "D.card ≤ Hypergraph", "D.card < Hypergraph"),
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
        args = ["lake", "env", "lean", "-j1", "-DwarningAsError=true",
                str(file.relative_to(formal))]
        test = sp.run(args, cwd=formal, text=True, capture_output=True)
        log = test.stdout + test.stderr
        if not changed:
            if test.returncode != 0 or log.strip():
                raise RuntimeError(log)
            print("Accepted six unchanged signatures.", flush=True)
            continue
        if test.returncode != 1 or any(term in log.lower() for term in
                ["unknown module", "unknown identifier", "unexpected token",
                 "unexpected end", "invalid field", "maximum recursion",
                 "maximum number of heartbeats", "out of memory"]):
            raise RuntimeError(log)
        errors = re.findall(r"Signature.lean:(\d+):\d+: error: (.*)", log)
        if [int(n) for n, _ in errors] != [11, 16, 21, 27, 34, 41]:
            raise RuntimeError(log)
        for (line, reason), (label, _, _) in zip(errors, edits):
            if "type mismatch" not in reason.lower():
                raise RuntimeError(log)
            print(f"Rejected edit to {label} at line {line}. {reason}", flush=True)
