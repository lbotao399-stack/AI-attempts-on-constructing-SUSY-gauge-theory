from fractions import Fraction as F
from itertools import product
# Exact two-site-frame factor table, conditional on one fixed fine U.
# An original mark does not depend on t; different outer U rows below have different cofactor marks.
prior=(F(1,3),F(2,3))
B=[ [((F(1,2),F(2),F(1,3)), (F(1,2),F(1),F(-1,2))),
     ((F(2,3),F(3),F(1,2)), (F(1,3),F(1),F(-1,4)))],
    [((F(1,4),F(1),F(0)), (F(3,4),F(4),F(3,4))),
     ((F(1,2),F(2),F(2,3)), (F(1,2),F(1),F(-1,4)))] ]
Lj=[[sum(p*k for p,k,r in b) for b in row] for row in B]
Jj=[[sum(p*k*r for p,k,r in b) for b in row] for row in B]
W=sum(prior[s]*Lj[s][0]*Lj[s][1] for s in range(2))
J=sum(prior[s]*(Jj[s][0]*Lj[s][1]+Lj[s][0]*Jj[s][1]) for s in range(2))
enum=[(prior[s]*p*k*q*l,r+t) for s in range(2) for p,k,r in B[s][0] for q,l,t in B[s][1]]
assert W==sum(a for a,r in enum) and J==sum(a*r for a,r in enum)
assert W!=sum(prior[s]*Lj[s][0] for s in range(2))*sum(prior[s]*Lj[s][1] for s in range(2))
# Marginalized edge contributes conditional unity regardless of shared frame.
for p in (F(1,7),F(5,9)):assert p*1+(1-p)*1==1
# Three outer raw rows, including an atom with u=0 and nonzero raw cofactor.
rows=[
 (W,J,(W,2*W),(J,2*J)),
 (F(-1,3),F(2,5),(F(1,5),F(1,2)),(F(-1,9),F(3,8))),
 (F(0),F(0),(F(1,7),F(2,9)),(F(1,14),F(-1,9))),
]
def A(col,i=None):return sum(r[col] if i is None else r[col][i] for r in rows)/3
D,T=A(0),A(1)
assert D!=0
K=F(3,11) # arbitrary shared log-normalizer contact f*m
assert sum(u*a for (u,j,v,h),(a,b,c,d) in product(rows,repeat=2))/9==D*D
for i in (0,1):
 C,Y=A(2,i),A(3,i)
 assert D*(Y-K*C)-C*(T-K*D)==D*Y-C*T
 est=sum((h[i]*a+d[i]*u-v[i]*b-c[i]*j)/2 for (u,j,v,h),(a,b,c,d) in product(rows,repeat=2))/9
 assert est==D*Y-C*T
print("exact joint bond elimination, shared-frame countercontrol, zero-row 18-vector identity shapes passed")
