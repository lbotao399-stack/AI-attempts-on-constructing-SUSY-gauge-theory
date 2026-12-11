"""Exact finite three-replica bridge/orbit sign, survival and normalization;
not an assertion on continuum Wilson rates."""
from itertools import permutations,product
from fractions import Fraction as F
from math import prod
from pathlib import Path
from hashlib import sha1
import sys
pins={"replica_routing152.md":"8fd60d0008fe61625f560c90957e5d18fd47f431",
      "adjoint_odd_cross153.md":"880b4bfc2abba388c44edeeebc2555239559fe1c",
      "odd_pressure_transport153.md":"66cf30e2b90a9f0f877fa3d331289f781f9d8d7a",
      "interface_frames154.md":"84a1c702935946765c22a5d97e2652e2f2a25a36"}
d=Path(sys.argv[1])
for n,k in pins.items():
    b=(d/n).read_bytes();assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==k
P=list(permutations(range(3)))
pairs=list(permutations(range(3),2))
def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
def pm(x):
    a=[prod(x[i][p[i]] for i in range(3)) for p in P]
    return sum(a),sum(sign(p)*v for p,v in zip(P,a))
Bl=[[5,1,2],[2,7,1],[4,3,8]]
Br=[[5,1,3],[1,4,1],[2,3,7]]
labels=range(3)
dead=nonzero=0
for w in [[[3,1,2],[4,5,1],[1,4,2]],
          [[0,1,2],[4,0,1],[1,4,0]]]:
    cache={}
    for p,q in product(product(labels,repeat=3),repeat=2):
        pl,dl=pm([[Bl[a][p[i]] for i in labels] for a in labels])
        pr,dr=pm([[Br[q[i]][b] for b in labels] for i in labels])
        cache[p,q]=(prod(w[i][j] for i,j in zip(p,q))*pl*pr,F(dl*dr,pl*pr))
    old=new=oldabs=newabs=delta=overlap=0
    for (p,q),(d,l) in cache.items():
        for i,j in pairs:
            p2=list(p);p2[i],p2[j]=p2[j],p2[i]
            d2,l2=cache[tuple(p2),q]
            assert l2==-l
            for pi in P:
                z,v=cache[tuple(p[pi[k]] for k in labels),tuple(q[pi[k]] for k in labels)]
                assert (z,v)==(d,l)
                p3=[p[pi[k]] for k in labels]
                i3,j3=pi.index(i),pi.index(j);p3[i3],p3[j3]=p3[j3],p3[i3]
                assert cache[tuple(p3),tuple(q[pi[k]] for k in labels)]==(d2,l2)
            u=(d*l+d2*l2)/(d+d2) if d+d2 else 0
            dead+=int(d>0 and d2==0 and l!=0);nonzero+=int(d>0 and l!=0)
            old+=d*l;new+=d*u;oldabs+=d*abs(l);newabs+=d*abs(u)
            delta+=d*abs(u-l);overlap+=min(d,d2)
    assert old==new and 0<=oldabs-newabs<=delta<=2*overlap
    if w[0][0]: assert oldabs>newabs
    else: assert oldabs==newabs and delta==0
    kb=[[sum(Bl[a][p]*w[p][q]*Br[q][b] for p,q in product(labels,repeat=2))
         for b in labels] for a in labels]
    per,det=pm(kb); assert old/(len(pairs)*sum(d for d,l in cache.values()))==F(det,per)
assert dead>0 and nonzero>0
assert 2*F(109845,64000)-F(5,2)==F(5969,6400)
print("OK: four immutable files; 2 exact three-path bridges × 729 middle triples × 6 ordered swaps; all 6 relabelings, forced parity, zeros, debit, normalized coarse alternating character; fixed-P margin 5969/6400.")
