"""Exact original thermal strip combinatorics and barrier constants."""
from fractions import Fraction as F
N=42
path=[]
z=[0,0,0]
for i in range(3):
    for _ in range(N//2):
        path.append((tuple(z),i))
        z[i]=(z[i]+1)%N
assert len(path)==63 and len(set(path))==63
plaquettes={(t,x,i) for x,i in path for t in range(N)}
assert len(plaquettes)==len(path)*N
barrier=2*F(1,8)**2/len(plaquettes)
assert barrier==F(1,84672)
q=F(1,28)
assert q*q/2-q**4/24 > F(1,2592)
assert len(plaquettes)*barrier/2==F(1,8)**2
print("PASS: 2646 distinct original thermal-strip plaquettes, barrier 1/84672, exact seam gap margin")
