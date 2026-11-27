from fractions import Fraction as F
from math import isqrt
from itertools import combinations,permutations
from runpy import run_path
from pathlib import Path
def exact_width(n, adj):
    allbits=(1<<n)-1; dp=[n]*(1<<n);dp[0]=0
    for gone in range(1<<n):
        stay=allbits^gone
        rem=stay
        while rem:
            bit=rem&-rem;rem^=bit; v=bit.bit_length()-1
            reach=adj[v]; active=reach&gone
            while active:
                j=active&-active; active^=j
                fresh=adj[j.bit_length()-1]&~reach
                reach|=fresh;active|=fresh&gone
            degree=(reach&stay&~bit).bit_count()
            step=gone|bit
            dp[step]=min(dp[step],max(dp[gone],degree))
    return dp[-1]
assert exact_width(4,[0b1010,0b0101,0b1010,0b0101])==2
assert exact_width(16,[sum(1<<(v^(1<<a)) for a in range(4)) for v in range(16)])==6
print("exact subset-DP treewidth Q4 = 6")
this=Path(__file__).resolve().parent
d=run_path(str(this/"verify_c15_n6_axial_factor_quotient_v2.py"))
tab=d["edge"](0,0)[0][1]
W0=d["W0"]
scale=10**18
def enclosure(atom):
    if len(atom)!=1:return None
    (sgn,a,b),w=atom[0]
    assert w==W0
    t=isqrt((scale**2*a)//b)
    return (t,t+1) if sgn>=0 else (-t-1,-t)
selected=(0,3,7,14,21,30,40,57)
m=[[(enclosure(tab[i][j])) for j in selected] for i in selected]
for rr in combinations(range(len(selected)),4):
 for cc in combinations(range(len(selected)),4):
    if not all(m[i][j] is not None for i in rr for j in cc):continue
    bounds=[(sum(m[i][j][0] for i,j in zip(rr,perm)),sum(m[i][j][1] for i,j in zip(rr,perm))) for perm in permutations(cc)]
    sb=sorted(bounds, reverse=True)
    if sb[0][0]>max(x[1] for x in sb[1:]):
        print("rank>=4 exact maximum-exponent witness",tuple(selected[i] for i in rr),tuple(selected[j] for j in cc))
        raise SystemExit(0)
raise AssertionError("no exact rank witness found")
