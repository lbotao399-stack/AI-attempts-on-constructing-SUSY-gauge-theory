"""Two-slot exact symbolic model of charge-filtration projection.
Independent model of projection Taylor reasoning (not interacting transfer).
Rank-one graph projections in each slot preserve leading own chirality but mix
opposite chirality in lower degree. Complete lower lists project equivariantly.
"""
import sympy as s
from itertools import product
from math import factorial
I=s.I
# Slots: alpha 0=plus, 1=minus. Row chirality from the matching band.
# Coefficients of (Pi_alpha(t))_{alpha,beta} through order 3.
coeff={(0,0):(1,0,-1,0),(1,1):(1,0,-1,0),
       (0,1):(0,1,0,-1),(1,0):(0,-1,0,1)}
labels=[(a,b,d,e) for d in range(4) for e in range(4-d)
        for a,b in product(range(2),repeat=2)]
labels.sort(key=lambda x:(x[2]+x[3],x[2],x[0],x[1]))
n=len(labels); idx={x:i for i,x in enumerate(labels)}
R=s.zeros(n)
for i,(b1,b2,d,e) in enumerate(labels):
    for a1,a2 in product(range(2),repeat=2):
        for j in range(d+1):
            for k in range(e+1):
                c=coeff[a1,b1][j]*coeff[a2,b2][k]
                if c:
                    R[i,idx[(a1,a2,d-j,e-k)]]+=c*factorial(d)//factorial(d-j)*factorial(e)//factorial(e-k)
assert R.det()==1
rho=s.diag(*[(I if a==0 else -I)*(I if b==0 else -I) for a,b,d,e in labels])
# Individual reading not equivariant.
assert rho*R != R*rho
bad=R[idx[(1,0,1,0)],idx[(0,0,0,0)]]
assert bad==1 and rho[idx[(1,0,1,0)],idx[(1,0,1,0)]]!=rho[idx[(0,0,0,0)],idx[(0,0,0,0)]]
count=0
for w in range(4):
    k=sum(d+e<=w for _,_,d,e in labels)
    Rw=R[:k,:]
    assert Rw[:,k:]==s.zeros(k,n-k)
    assert Rw[:,:k].det()==1
    # If all lower reads vanish, first nonzero weight reads are equivariant.
    lo=sum(d+e<w for _,_,d,e in labels)
    assert (R*rho-rho*R)[lo:k,lo:]==s.zeros(k-lo,n-lo)
    # Model equivariant lifts: identity in low moments and arbitrary same-charge higher tail.
    D=s.zeros(n,k)
    for j in range(k):
        D[j,j]=1
        for r in range(k,n):
            if rho[r,r]==rho[j,j]:
                D[r,j]=s.Rational((r+3*j)%5-2,7)
    assert rho*D==D*rho[:k,:k]
    P=D*(Rw*D).inv()*Rw
    assert P*P==P and P*D==D
    assert rho*P==P*rho
    # On lower-zero elements, P_w coefficient vector (top block) has correct phase.
    assert (Rw*(s.eye(n)-P))==s.zeros(k,n)
    count+=8
# Remove a needed lower reading while retaining the higher wrong-charge reading:
# a single row r then its kernel is not stable under rho.
row=R[idx[(1,0,1,0)],:]
kernel=row.nullspace()
assert any(row*rho*v != s.zeros(1,1) for v in kernel)
print("PASS",count,"multi-slot filtration/projection assertions; incomplete lower-list mutant fails")
