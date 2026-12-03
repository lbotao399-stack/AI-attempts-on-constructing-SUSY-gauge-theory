"""Check the replay outputs fit the exact decimal boxes in the interval assembly."""
import re
import sys
from decimal import Decimal as D, getcontext
from pathlib import Path

getcontext().prec = 70
centers = [D(x)*D("1e-29") for x in (
    "-16.0519188","-.436014140","13.3454703",".635614369",
    "-2.68463343","-.0972174183","1.74722466","1.54579839",
    "-2.90256828","-.0752994905")]
caps = [D(x)*D("1e-29") for x in (".078",".067",".047",".107",".061")]
tails = [D(x)*D("1e-32") for x in ("72","64","45","98","57")]
s = Path(sys.argv[1]).read_text()
r = [D(x) for x in re.search(r"six-link node 70 r \[([^\]]+)\]", s).group(1).split()]
e = [D(x) for x in re.search(r"FRO-CUBIC-rad 70 \[([^\]]+)\]", s).group(1).split()]
assert len(r)==10 and len(e)==5
for j in range(10):
    # Covers text re-rounding of all centers and radii in the NumPy output.
    assert abs(r[j]-centers[j])+e[j//2]+tails[j//2]+D("2e-35") < caps[j//2]
s = Path(sys.argv[2]).read_text()
p, ep, *_ = [D(x) for x in re.search(r"VAC_A_B_AND_FULL ([^\n]+)",s).group(1).split()]
guard = D("1.1e-10")
assert p-ep > 0 and (p+ep)**2 < D(".954")
# |log(V/(p_A p_B))| < guard; bound exp on both sides conservatively.
assert (p-ep)**2*(1-guard) > D(".95343729")
assert (p+ep)**2/(1-guard) < D(".95343744")
print("Six-link posterior, complete spin boxes, integrated factor and vacuum guards passed.")
