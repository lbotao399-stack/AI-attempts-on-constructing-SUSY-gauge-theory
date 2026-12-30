"""Exact quaternion restricted replacement-volume identity on arbitrary true subsets."""
import runpy, sys
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
reference=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2]/"post100_actual_physical_source50_20261230"/"checks"/"source50-quaternion-volume-check.py"
m=runpy.run_path(str(reference))
q,zero,one,add,neg,smul,conj,mul,n2,det,rownorm,frame=(m[x] for x in ["q","zero","one","add","neg","smul","conj","mul","n2","det","rownorm","frame"])
n_test=0
for n in range(3,7):
 for k in [0,2,8,20]:
  Q=frame(n,k); U=[r[:2] for r in Q]; u=[smul(r[2],F(5,7)) for r in Q]
  for j in range(n+1):
   for B in combinations(range(n),j):
    L=sum(rownorm(U[i]) for i in B);un=sum(n2(u[i]) for i in B)
    c=[zero,zero]
    for i in B:
     for a in range(2):c[a]=add(c[a],mul(conj(U[i][a]),u[i]))
    v=sum(det([u[i],U[i][1]],[u[j],U[j][1]])+det([U[i][0],u[i]],[U[j][0],u[j]]) for i,j in combinations(B,2))
    assert v==L*un-sum(n2(w) for w in c)
    outside=[zero,zero]
    for i in set(range(n))-set(B):
     for a in range(2):outside[a]=add(outside[a],mul(conj(U[i][a]),u[i]))
    assert c==[neg(w) for w in outside]
    assert sum(n2(w) for w in c)<=sum(n2(u[i]) for i in set(range(n))-set(B))
    n_test+=1
print(f"PASS {n_test} exact restricted quaternion replacement-volume identities, including deficient subsets")
