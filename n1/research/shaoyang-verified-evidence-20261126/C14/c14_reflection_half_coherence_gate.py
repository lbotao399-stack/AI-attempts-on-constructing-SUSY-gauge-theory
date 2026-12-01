from fractions import Fraction as F
from collections import defaultdict

# Exact falsifier of an inference from abstract Gram positivity.
eps = F(1,32)
rows = [F(1),F(-1)+eps]
gram = [[a*b for b in rows] for a in rows]
z = sum(sum(row) for row in gram)
tv = sum(sum(map(abs,row)) for row in gram)
assert gram[0][0]*gram[1][1]-gram[0][1]**2 == 0
assert z==eps**2 and tv/z==3969
print("positive rank-one Gram with projected TV/Z",tv/z)

# An exact conditional-sign overlap check; no interpretation as physical gauge.
p = [F(5),F(-2),F(-3),F(1,2)]
w = [F(1,4),F(1,4),F(1,3),F(1,6)]
abs_full = sum(a*abs(b) for a,b in zip(w,p))
last = F(0)
for bins in [[0,0,0,0],[0,0,1,1],[0,1,2,3]]:
    u,v = defaultdict(F),defaultdict(F)
    for a,b,c in zip(w,p,bins):
        u[c]+=a*max(b,0)
        v[c]+=a*max(-b,0)
    observed=sum(abs(u[c]-v[c]) for c in set(bins))
    assert observed+2*sum(min(u[c],v[c]) for c in set(bins))==abs_full
    assert observed>=last
    last=observed
assert last==abs_full
print("refinement sign-overlap identity and exact monotone projected variation")
