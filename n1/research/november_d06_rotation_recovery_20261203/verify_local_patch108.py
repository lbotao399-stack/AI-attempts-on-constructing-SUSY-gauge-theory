"""Independent finite-algebra sanity checks; no simulation of the native Wilson law."""
import itertools as it
from fractions import Fraction as F
from math import exp
from cmath import log

# Quotient comparison on a genuinely signed vacuum, not a body w/o Berezin.
cnt = 0
for d in (0, .1, .7, 2, 4):
    a = [1-1e-6, .4e-6, .6e-6]
    for s in it.product((-1, -.1, 0, .5, 1),repeat=3):
        T = [exp(d*x) for x in s]; m = sum(x*y for x,y in zip(a,T))
        b = [x*y/m for x,y in zip(a,T)]; e=sum(b[1:])
        assert e <= exp(2*d)*1e-6*(1+1e-12)
        p=b[0]-b[1]+b[2]/3
        assert 1-2*e-1e-12<=p<=1+1e-12
        for z in (0,.12, -.17j, .1+.1j):
            # A signed finite insertion, B is the same integrand on Gamma.
            S=[1+z,-1-z/2,1/3+z*1j]
            A=sum(x*y for x,y in zip(b,S)); B=b[0]*S[0]
            assert abs((log(A)-log(p))-(log(B)-log(b[0])))<=4.5*e+1e-12
            cnt+=1
# Enumerate EVERY possible edit of toy red labels; robust connected partial
# witness with incidence q is necessary even when edit positions are chosen
# after the configuration. Twelve faces in a circular graph, k=1 toggles any
# subset of the two faces incident to an edge. J=5.
gc=0; n=12; J=5
windows=[sum(1<<((p+j)%n) for j in range(J)) for p in range(n)]
for v in range(1<<n):
    protected=all((v&s).bit_count()<J-2 for s in windows)
    for i in range(n):
        pair=[i,(i+1)%n]
        for move in (0,1<<pair[0],1<<pair[1],(1<<pair[0])|(1<<pair[1])):
            w=v^move
            if protected: assert all((w&s)!=s for s in windows)
            gc+=1
# Actual 4D torus oriented incidence counted from full plaquette words.
N=4
from collections import Counter
edge=Counter()
def sh(x,i): return tuple((u+int(i==j))%N for j,u in enumerate(x))
for x in it.product(range(N),repeat=4):
    for i,j in it.combinations(range(4),2):
        for e in ((x,i),(sh(x,i),j),(sh(x,j),i),(x,j)): edge[e]+=1
assert len(edge)==4*N**4 and set(edge.values())=={6}
print(f"passed {cnt} marked posterior/connected-log checks; {gc} adaptive local edits; all {len(edge)} 4D torus edge stars have 6 faces")
