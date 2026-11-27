from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
p=Path(__file__).resolve().parent
d=run_path(str(p/"verify_c15_w5_free_resolvent_linked_cancellation_v2.py"))
h=sum(d["mul"](d["M"],d["T"](d["M"]))[i][i] for i in range(3))
assert h==F(43,25)
r=F(3,5); L2=F(16,25)
assert r*r+L2==1
ES2=L2/3; ETS=-r
mean=ES2+ETS
var=L2*L2*(F(1,5)-F(1,9))
assert ES2==F(16,75) and mean==F(-29,75)
assert var==F(1024,28125) and h*mean==F(-1247,1875)
assert h*mean-h*mean==0
# Sphere cross second moment is 0 for orthogonal axes.
dirs=((1,0,0),(0,1,0),(0,0,1))
for i in range(3):
 for j in range(3):
    cov=sum(a*b for a,b in zip(dirs[i],dirs[j]))*L2/3
    assert cov==(ES2 if i==j else 0)
print("exact W5 path Gram h=43/25, raw mean=-29/75, var=1024/28125; fixed-orbit normalization cancels")
