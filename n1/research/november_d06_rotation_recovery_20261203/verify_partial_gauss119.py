"""Exact arithmetical checks. No sampling/float or replacement of the AP ensemble."""
from fractions import Fraction as F
from functools import lru_cache
from math import prod
from itertools import product

@lru_cache(None)
def sphere(a,b,c,d):
    if any(v%2 for v in (a,b,c,d)): return F(0)
    return F(prod(prod(range(1,v,2)) for v in (a,b,c,d)),prod(range(4,4+a+b+c+d,2)))
# Character kernel at the SU(2) identity: K(w)=sum_{n=0}^24 (n+1)U_n(w).
k=[0]*25; old=[]; cur=[1]
for n in range(25):
    for j,v in enumerate(cur):k[j]+=(n+1)*v
    nx=[0]+[2*v for v in cur]; nx[:len(old)]=[nx[j]-v for j,v in enumerate(old)]
    old,cur=cur,nx
assert sum(k)==sum((n+1)**2 for n in range(25))==5525
checks=0
for a in range(25):
  for b in range(25-a):
    for c in range(25-a-b):
      for d in range(25-a-b-c):
        at_identity=int(b==c==d==0)
        assert sum(coeff*sphere(a+j,b,c,d) for j,coeff in enumerate(k))==at_identity
        checks+=1
print(f'Peter–Weyl: exact Haar reproducer on all {checks} quaternion monomials of degree ≤24; D=5525')
# Local half-ball reproducer, radial evaluation with t² dt.
# Rational interpolation R(z)=c prod_{j=1}^{48}(z-j)/prod_{i=0}^{48}(z+3+i)
# with R(0)=1. Residues b_i give rational polynomial K(t) via moments.
D=48
amp=F(prod(range(3,3+D+1)),prod(-j for j in range(1,D+1)))
bb=[amp*F(prod(-3-i-j for j in range(1,D+1)),prod(m-i for m in range(D+1) if m!=i)) for i in range(D+1)]
for j in range(D+1):assert sum(b/F(i+j+3) for i,b in enumerate(bb))==int(j==0)
n_digits=len(str(int(sum(map(abs,bb)))))
print(f'Exact radial half-ball Haar localization: 49 weighted monomial reproducer identities; residue sup bound ≤10^{n_digits}')
# SU(2) fundamental q_p'' including reversed orientations and noncommuting axes.
def qm(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f)
def qc(x): return (x[0],-x[1],-x[2],-x[3])
def qs(x,r): return tuple(v*r for v in x)
def shift(p,i): return tuple((v+int(j==i))%3 for j,v in enumerate(p))
def addq(a,b): return tuple(x+y for x,y in zip(a,b))
def seq(xs):
    y=(1,0,0,0)
    for x in xs:y=qm(y,x)
    return y
S=[(p,i) for p in product(range(3),repeat=3) for i in range(3)]
q={}; g={}; r={}; rates={}
for j,e in enumerate(S):
    q[e]=tuple(F(x,5) for x in ([3,4,0,0],[4,0,3,0],[3,0,0,-4])[j%3]); u=F((j*13+5)%8,31) if j%3==1 or j in (7,19,33) else 0
    g[e]=(0,)+tuple(u*int(t==(j//3+2*j)%3) for t in range(3));r[e]=u
    rates[e]=(q[e],qm(g[e],q[e]),qm(g[e],qm(g[e],q[e])))
second=0; budget=0; inc={e:0 for e in S}; mx=0
for p in product(range(3),repeat=3):
  for i in range(3):
    for j in range(i+1,3):
      edges=((p,i),(shift(p,i),j),(shift(p,j),i),(p,j)); a=sum(r[e] for e in edges);budget+=a*a
      legs=[rates[e] if l<2 else tuple(qc(v) for v in rates[e]) for l,e in enumerate(edges)]
      q2=sum(seq([legs[z][int(z==b)+int(z==c)] for z in range(4)])[0] for b in range(4) for c in range(4))
      assert abs(q2)<=a*a;second+=q2;mx=max(mx,abs(q2))
      for e in edges:inc[e]+=1
assert set(inc.values())=={4} and 0<mx and abs(second)<=budget<=4*sum(r.values())**2 and budget<=16*sum(v*v for v in r.values())
print('Exact noncommuting SU(2) Wilson oriented plaquettes: 81 Hessians, degree four incidence, sharp total-angle and square-angle envelopes')
# One-cut Hölder, with actual nontrivial complement to P_out and P a proper subspace.
def mt(a):return list(zip(*a))
def mm(a,b):return [[sum(x*y for x,y in zip(i,j)) for j in mt(b)] for i in a]
def mp(a,n): return a if n==1 else mm(a,mp(a,n-1))
def tr(a):return sum(a[i][i] for i in range(len(a)))
X=[[2,1,0,0],[1,3,0,0],[0,0,7,0],[0,0,0,19]];P=[[1,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0]];O=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,0]];tau=[[1,0,0,0],[0,F(3,5),F(-4,5),0],[0,F(4,5),F(3,5),0],[0,0,0,1]]
assert mm(O,tau)==mm(tau,O) and mm(P,tau)!=mm(tau,P)
for n in range(2,12):
    phys=tr(mm(P,mp(X,n))); out=tr(mm(O,mp(X,n))); a=mm(mm(tau,X),mt(tau)); one=tr(mm(mm(P,mp(X,n-1)),a))
    bogus=tr(mm(mm(P,mp(X,n-1)),mm(mm(tau,mm(P,X)),mt(tau))))
    assert one>bogus and 0<phys<out and one**n<=phys**(n-1)*out
print('Exact rational Schatten comparison at clocks N=2..11; inserting fictitious physical midpoint changes the predicted trace')
assert F(2)*F(101,100)**2*F(43,100)<F(88,100)<F(99,100)
print('Medium chord norm budget: 2·1.01²·0.43 < 0.88 < 0.99')
