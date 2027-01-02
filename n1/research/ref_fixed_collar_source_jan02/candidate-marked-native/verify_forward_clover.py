from fractions import Fraction as f
from itertools import product, combinations
import sympy as s
I=s.I
sig=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
Id=s.eye(2)
# Exact quaternion SU(2) matrices in fundamental convention.
def su(a,b,c,d):
 return a*Id+I*(b*sig[0]+c*sig[1]+d*sig[2])
vals=[Id,su(f(3,5),f(4,5),0,0),su(f(5,13),0,f(12,13),0),su(f(7,25),0,0,f(24,25))]
N=4
sites=list(product(range(N), repeat=4))
def step(x,i,t):return tuple((v+(t if k==i else 0))%N for k,v in enumerate(x))
def get(U,x,i,sgn):return (U.get((x,i),Id),step(x,i,1)) if sgn==1 else (U.get((step(x,i,-1),i),Id).H,step(x,i,-1))
def path(U,x,word):
 p=Id
 for i,sgn in word:
  a,x=get(U,x,i,sgn);p=p*a
 return s.simplify(p),x
def loop(U,x,i,j,si,sj):
 return path(U,x,[(i,si),(j,sj),(i,-si),(j,-sj)])[0]
def cur(U,x,i,j,si,sj):
 q=loop(U,x,i,j,si,sj)
 return s.simplify((q-q.H)/(2*I))
def normal(U,x,i,j,si,sj):
 y=x; route=[]
 if si==-1: route.append((i,-1))
 if sj==-1: route.append((j,-1))
 T,y=path(U,x,route)
 return s.simplify(si*sj*T*cur(U,y,i,j,1,1)*T.H)
for seam in [False,True]:
 U={(x,k):vals[(sum((a+1)*v for a,v in enumerate(x))+2*k)%len(vals)] for x in sites for k in range(4)}
 x=(0,0,0,0) if seam else (2,2,2,2)
 for i,j in combinations(range(4),2):
  for si,sj in product([1,-1],repeat=2):
   assert s.simplify(cur(U,x,i,j,si,sj)-normal(U,x,i,j,si,sj))==s.zeros(2)
# Explicit actual small one-backward-link obstruction, no wrap issue with N=4.
x=(0,0,0,0); i,j=0,1
U={(step(x,i,-1),i):su(f(99999999,100000001),f(20000,100000001),0,0)}
for r,t in combinations(range(4),2):assert cur(U,x,r,t,1,1)==s.zeros(2)
C=cur(U,x,i,j,-1,-1)
assert C==-f(20000,100000001)*sig[0]
# Distinct single link at the opposite lower corner affects only the -- clover.
U={(step(step(x,i,-1),j,-1),i):su(f(99999999,100000001),f(20000,100000001),0,0)}
assert all(cur(U,x,r,t,1,1)==s.zeros(2) for r,t in combinations(range(4),2))
clover=sum((si*sj*cur(U,x,i,j,si,sj) for si,sj in product([1,-1],repeat=2)),s.zeros(2))/4
assert clover==f(5000,100000001)*sig[0]
print("PASS 48 oriented plaquette transport identities incl wrap; all six forward curvatures zero, negative-negative F_01 color0=-20000/100000001; opposite-corner clover color0=5000/100000001")
