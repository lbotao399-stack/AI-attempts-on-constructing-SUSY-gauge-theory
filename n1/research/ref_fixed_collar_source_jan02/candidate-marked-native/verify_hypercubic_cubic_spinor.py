"""Hom_{lifted proper signed rotations}(Sym^3 Dirac,Dirac) in actual gamma basis.
Quarter-turn lifts R=(I+gamma_i gamma_j)/sqrt(2). Clear sqrt(2):
equivariance A Sym^3(U)=2U A, U=I+gamma_i gamma_j.
All integer Gaussian coefficients. Full rank modulo 1009 with i->? proves
full rank in Q(i); no floating tolerance or inferred continuum symmetry.
"""
import sympy as S
from itertools import combinations,combinations_with_replacement,product
exec(open('verify_flat_constant_fierz.py').read().split('checks=0')[0])
mons=list(combinations_with_replacement(range(4),3))
idx={m:i for i,m in enumerate(mons)}
p=1009
iroot=next(i for i in range(p) if i*i%p==p-1)
def mod(z):
    a,b=S.expand(z).as_real_imag()
    return (int(a)+iroot*int(b))%p
def sym3(U):
    V=S.zeros(20)
    for k,m in enumerate(mons):
        for inds in product(range(4),repeat=3):
            coeff=U[inds[0],m[0]]*U[inds[1],m[1]]*U[inds[2],m[2]]
            if coeff:V[idx[tuple(sorted(inds))],k]+=coeff
    return V
def rank(rows,n):
    piv={}
    for row in rows:
        row=list(row)
        for j in sorted(piv):
            c=row[j]
            if c:row=[(a-c*b)%p for a,b in zip(row,piv[j])]
        j=next((i for i,v in enumerate(row) if v),None)
        if j is not None:
            z=pow(row[j],-1,p);piv[j]=[(a*z)%p for a in row]
    return len(piv)
rows=[]
for a,b in combinations(range(4),2):
    U=S.eye(4)+g[a]*g[b]
    V=sym3(U)
    assert (U.conjugate().T*U-2*S.eye(4)).applyfunc(S.simplify)==S.zeros(4)
    for i,k in product(range(4),range(20)):
        row=[0]*80
        # A*V -2*U*A
        for j in range(20):row[20*i+j]+=mod(V[j,k])
        for r in range(4):row[20*r+k]-=2*mod(U[i,r])
        rows.append([q%p for q in row])
    print('plane',a,b,'cumulative rank',rank(rows,80))
assert rank(rows,80)==80
print('PASS full rank 80/80 over',p,'i=',iroot,'; hence no nonzero complex intertwiner.')
# Explicit full minor certificate and an independent exact Gaussian determinant.
exact_rows=[]
for a,b in combinations(range(4),2):
    U=S.eye(4)+g[a]*g[b];V=sym3(U)
    for i,k in product(range(4),range(20)):
        row=[S.Integer(0)]*80
        for j in range(20):row[20*i+j]+=V[j,k]
        for r in range(4):row[20*r+k]-=2*U[i,r]
        exact_rows.append(row)
piv={};chosen=[]
for ix,row in enumerate(rows):
    row=list(row)
    for j in sorted(piv):
        q=row[j]
        if q:row=[(a-q*b)%p for a,b in zip(row,piv[j])]
    j=next((i for i,v in enumerate(row) if v),None)
    if j is not None:
        q=pow(row[j],-1,p);piv[j]=[(a*q)%p for a in row];chosen.append(ix)
    if len(chosen)==80:break
M=S.Matrix([exact_rows[i] for i in chosen])
from sympy.polys.matrices import DomainMatrix
det=DomainMatrix.from_Matrix(M).det()
det=DomainMatrix.from_Matrix(M).domain.to_sympy(det)
assert det!=0
assert mod(det)!=0
print('exact selected 80x80 minor row indices:',chosen)
print('exact Gaussian determinant:',det,'mod1009:',mod(det))
