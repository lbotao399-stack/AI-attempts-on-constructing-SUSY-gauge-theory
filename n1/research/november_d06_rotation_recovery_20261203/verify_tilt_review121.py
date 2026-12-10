"""Independent rational/polynomial replay. Q8 is a finite ordering check, not the Wilson law."""
from fractions import Fraction as F
from math import comb
from itertools import product

# SU(2) character identity checked as a polynomial in free x, not a sampled angle.
def lin(*terms):
    v=[sum(c*(p[i] if i<len(p) else 0) for c,p in terms)
       for i in range(max(len(p) for _,p in terms))]
    while len(v)>1 and v[-1]==0: v.pop()
    return v
u0,un=[0],[1]; s=[0]
for n in range(1,129):
    s=lin((1,s),(n,un))
    up=lin((2,[0]+un),(-1,u0))
    assert lin((n+1,un),(-n,up))==lin((2,s),(-2,[0]+s))
    assert 6*sum(k*k for k in range(1,n+1))==n*(n+1)*(2*n+1)
    u0,un=un,up

# The ordered commutator: actual quaternion group Q8 subset SU(2). Central positive
# jump classes with unequal weights. Two chord types u=sqrt(2),2 encoded by the two
# integral occupation numbers; inversion leaves both unchanged. Normal order by ALL
# final translations; do not reorder individually noncommuting group variables.
def qm(x,y):
    a,b=x%4,y%4; sign=(x//4)^(y//4)
    if not a or not b:return 4*sign+(a or b)
    if a==b:return 4*(1-sign)
    return 4*(sign ^ ((a,b) not in ((1,2),(2,3),(3,1)))) + 6-a-b
def inv(x):return x if x%4==0 else x^4
assert qm(1,2)!=qm(2,1) and qm(1,inv(1))==0
G=range(8)
L=lambda h,v:[v[qm(inv(h),x)] for x in G]
jumps=[(h,0,h%4) for h in G if h%4]+[(4,1,5)]
a=[0,2,-5,3,7,1,4,-6]
b=[3,1,-2,4,5,-3,7,0]
# Matrix entry from blocks D_i A D_j b, D_i central character projectors.
def char(i,g):
    a=g%4
    if i==4:return (2 if g==0 else -2) if a==0 else 0
    c=(-1 if i&1 else 1); d=(-1 if i&2 else 1)
    return (1,c,d,c*d)[a]
ds=[1,1,1,1,2]
proj=[[[F(ds[i]*char(i,qm(x,inv(y))),8) for y in G] for x in G] for i in range(5)]
assert all(sum(p[x][y] for p in proj)==int(x==y) for x in G for y in G)
def symbol(i,v):
    return sum(w*(1-F(char(i,h),ds[i])) for h,g,w in jumps if g==v)
lam=[[symbol(i,v) for i in range(5)] for v in range(2)]
pairs=list(product(range(5),repeat=2))
block={(i,j):[[b[y]*sum(proj[i][x][z]*a[z]*proj[j][z][y] for z in G)
                      for y in G] for x in G] for i,j in pairs}
terms={(0,0):a}; count=0
for n in range(8):
    for r in range(n+1):
        # r marks of the chord-2 class. True cumulative occupation; e.g. i,-i
        # contribute 2sqrt(2) to the gate even though their final shift is identity.
        coeff={(i,j):comb(n,r)*(lam[1][i]-lam[1][j])**r*
                (lam[0][i]-lam[0][j])**(n-r) for i,j in pairs}
        for x,y in product(G,repeat=2):
            ordered=terms.get((r,qm(x,inv(y))),[0]*8)[x]*b[y]
            spectral=sum(c*block[p][x][y] for p,c in coeff.items())
            assert ordered==spectral
            count+=1
    nxt={}
    for (r,g),v in terms.items():
        for h,k,w in jumps:
            out=nxt.setdefault((r+k,qm(h,g)),[0]*8)
            translated=L(h,v)
            for x in G:out[x]+=w*(v[x]-translated[x])
    terms=nxt

# Independent physical-calendar certificate. Log-envelope coefficients with
# separate total degree and tilted-leg contribution, no number of neighbors priced.
A=F(21,2); C=F(3,10)*(4/F(19,20))**2; alpha=F(27,100); rho=F(39,10)
assert 1+C/4<F(234,100) and 42+C*(A+A*A)<687
ret=F(234,100)*F(3,5)/(4*alpha*rho)+F(687,4000)/alpha
assert ret<F(99,100)
assert F(20,9*4000)<F(24,1000)**2
assert 2*4*F(22,25)*F(107,250)==F(9416,3125)>3
# Adjoint also uses actual a leg, rather than replacing it by min(a,b).
p=lambda j,s:4*j*s+2*s*s+3*s
for j,a,b in product(range(5),range(4),range(7)):
    assert p(j,b)/2+p(j+b,a)/2==p(j,a+b)/2
    assert p(j,a)/2+p(j+a,b)/2==p(j,a+b)/2
    assert p(j,a)<=p(j+b,a)
# Optional sharpening on the SAME physical far supplier. Only the limit and
# positive domination come from R120; no Bessel numerics are used.
q=F(22,25); v=F(27,25); rt=F(474,1000); h=1-q*q; AA=F(26,3)
assert v-v**3/6+v**5/120-v**7/5040>q and rt*rt<h
assert (3-2*q*q)*(1+2*v/3)/(h*rt)+2*q/(3*h)<26
assert F(20,9*2800)<F(29,1000)**2
assert 4*(F(16,100)/2+AA*F(29,1000))/F(95,100)<F(14,10)
assert 4*AA+C*(AA+AA*AA)<481
assert F(234,100)*F(3,5)/(4*alpha*rho)+F(481,2800)/alpha<F(97,100)
print(f'PASS: 128 formal-polynomial SU(2) identities; {count} independent exact noncommuting Q8 marked adjoint-action matrix entries; deterministic forward/reverse envelopes and strict physical/calendar slack')
