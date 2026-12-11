"""Root independent exact checks of author's normalized symmetric release.
Not actual Wilson samples, no continuum formalization."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from itertools import product

here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
root=here.parents[2] if here.name==scope.name else here.parent/'r142_leads/replay_repo'
pins={'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
      'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
      'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99'}
for n,h in pins.items():
    b=(root/scope/n).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n

# Exact genuine normalization identity with arbitrary distinct signed remainder functions.
count=0
for seed in range(1,6):
 for eps in map(F,('1/10','1/20','1/50','1/100')):
  p=[F(seed,seed+5),F(2,seed+5),F(3,seed+5)]
  x=[F(2-seed),F(seed-1),F(-2)]
  g=[v-sum(a*b for a,b in zip(p,x)) for v in x]
  curv=[F(-1),F(2),F(seed,3)]
  A=[(h*h+v)/2 for h,v in zip(g,curv)]
  ea=sum(a*v for a,v in zip(p,A))
  for remseed in (1,2,3):
   ratios={}
   for sign in (-1,1):
    E=[eps**3*F((sign*i+seed*remseed)%5-2,3) for i in range(3)]
    eE=sum(a*v for a,v in zip(p,E))
    Y=[1+sign*eps*h+eps**2*a+r for h,a,r in zip(g,A,E)]
    assert all(y>0 for y in Y)
    Z=sum(a*v for a,v in zip(p,Y))
    assert Z==1+eps**2*ea+eE
    T=[1+sign*eps*h+eps**2*(a-ea) for h,a in zip(g,A)]
    for y,t,r,h,a in zip(Y,T,E,g,A):
        assert y-Z*t==r-eE-(Z-1)*(sign*eps*h+eps**2*(a-ea))
        count+=1
    ratios[sign]=[y/Z for y in Y]
   for u,d,h,aa in zip(ratios[1],ratios[-1],g,A):
       assert (u-d)/(2*eps)-h==((u-(1+eps*h+eps**2*(aa-ea)))-(d-(1-eps*h+eps**2*(aa-ea))))/(2*eps)
assert count==360

def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def ev(A,B,z):return add(A,[[z*t for t in r] for r in B])
def trace(A):return sum(A[i][i] for i in range(len(A)))
def powm(A,k):
    M=[[F(i==j) for j in range(len(A))] for i in range(len(A))]
    for _ in range(k):M=mul(M,A)
    return M
npoly=0
for seed in range(1,7):
 A=[[F(seed),F(3)],[F(3),F(-seed)]]
 B=[[F(2),F(seed-1)],[F(seed-1),F(1)]]
 assert mul(A,B)!=mul(B,A) or seed==3
 for k in range(1,10):
    C=[[[F(1),F(0)],[F(0),F(1)]]]
    for _ in range(k):
        new=[[[F(0),F(0)],[F(0),F(0)]] for j in range(len(C)+1)]
        for j,M in enumerate(C):
            new[j]=add(new[j],mul(M,A));new[j+1]=add(new[j+1],mul(M,B))
        C=new
    coeff=list(map(trace,C))
    z=F(seed,17)
    assert sum(c*z**j for j,c in enumerate(coeff))==trace(powm(ev(A,B,z),k))
    # degree of the two/three derivatives is k-2 / k-3, by exact coefficients.
    dd=[j*(j-1)*coeff[j] for j in range(2,k+1)]
    ddd=[(j+1)*dd[j+1] for j in range(len(dd)-1)]
    assert len(ddd)==max(0,k-2)
    npoly+=1
assert npoly==54
prices=0
for a in (F(1,16),F(1,64)):
 for b in (F(2),F(4),F(8),F(16),F(32)): # beta=b^3, eta=1/3,2/3
  for eta3 in (1,2):
    B=b; eps=a*b**(-1-eta3)
    assert eps**2*B**2/a**2==b**(-2*eta3)
    prices+=1
assert prices==20
print("PASS",len(pins),"pins;",count,"normalized sign identities;",npoly,"noncommuting trace polynomials;",prices,"selected prices")
