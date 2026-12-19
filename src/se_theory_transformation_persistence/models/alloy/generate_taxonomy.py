# generate_taxonomy.py
#
# Generates the taxonomy block of observer_audit.als from the Lean source of
# se-theory-transformation (footprint, requirements), so the Alloy data cannot
# drift by hand-copying. Run from the repository root after `lake build`:
#
#   uv run python src/se_theory_transformation_persistence/models/alloy/generate_taxonomy.py
#
# With the argument `conflicts`, it also prints, to stderr, the operator pairs
# computed independently in Python for the ExpectedConflicts check.
import re
import sys
from pathlib import Path

src = Path(
    ".lake/packages/se-theory-transformation/SE/Transformation/Effect/Dimension.lean"
).read_text(encoding="utf-8")
dims = re.findall(
    r"^\s+\|\s+(\w+)\s*$",
    src[
        src.index("inductive Dimension") : src.index(
            "deriving DecidableEq", src.index("inductive Dimension")
        )
    ],
    re.MULTILINE,
)


def block(name, end):
    s = src.index(f"def {name} :")
    e = src.index(end, s)
    return src[s:e]


fp_text = block("footprint", "-- RR.DEFINES: TR.DEF.REQUIREMENTS")
rq_text = block("requirements", "-- RR.DEFINES: TR.DEF.CHARACTERISTIC")


def cases(text):
    parts = re.split(r"\|\s*OperatorCode\.(\w+)\s*=>", text)[1:]
    return {parts[i]: parts[i + 1] for i in range(0, len(parts), 2)}


fp = {}
for op, body in cases(fp_text).items():
    fp[op] = (
        dims if "referenceDimensions" in body else re.findall(r"Dimension\.(\w+)", body)
    )
rq = {}
for op, body in cases(rq_text).items():
    inner = body.strip().rstrip()
    clauses = re.findall(r"\[([^\[\]]*)\]", inner)
    rq[op] = [re.findall(r"Dimension\.(\w+)", c) for c in clauses]
ops = list(fp)
assert len(ops) == 17 and len(dims) == 11 and set(rq) == set(ops), (len(ops), len(dims))
out = [
    "-- === Taxonomy data, generated from se-theory-transformation ===",
    "-- (SE/Transformation/Effect/Dimension.lean: footprint, requirements).",
    "",
]
out.append("abstract sig Dim {}")
out.append("one sig " + ", ".join(dims) + " extends Dim {}")
out.append("")
out.append("abstract sig Op { footprint: set Dim }")
out.append("one sig " + ", ".join(ops) + " extends Op {}")
out.append("")
out.append("abstract sig Clause { owner: one Op, members: set Dim }")
names = []
for op in ops:
    for i, c in enumerate(rq[op], 1):
        names.append((f"{op}_{i}", op, c))
out.append("one sig " + ", ".join(n for n, _, _ in names) + " extends Clause {}")
out.append("")
out.append("fact taxonomy {")
for op in ops:
    out.append(f"  {op}.footprint = " + " + ".join(fp[op]))
for n, op, c in names:
    out.append(f"  {n}.owner = {op}")
    out.append(f"  {n}.members = " + " + ".join(c))
out.append("}")
print("\n".join(out))

if len(sys.argv) > 1 and sys.argv[1] == "conflicts":
    conf = [
        (p, b)
        for p in ops
        for b in ops
        if p != b and all(set(c) & set(fp[p]) for c in rq[b])
    ]
    print(len(conf), file=sys.stderr)
    for p in ops:
        bs = [b for (q, b) in conf if q == p]
        print(f"{p:3} preserving blocks: {' '.join(bs)}", file=sys.stderr)
    print("ALLOY:" + " + ".join(f"{p}->{b}" for p, b in conf), file=sys.stderr)
