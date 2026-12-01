from fractions import Fraction as Q
from itertools import product

def sk(v):
 a=[[Q(0)]*4 for _ in range(4)]
 for (i,j),x in zip(((i,j) for i in range(4) for j in range(i+1,4)),v):
  a[i][j]=Q(x);a[j][i]=-Q(x)
 return a
def tr(a):return sum(a[i][i] for i in range(4))
def mul(a,b):return [[sum(u*v for u,v in zip(row,c)) for c in zip(*b)] for row in a]
def add(a,b,t=1):return [[x+t*y for x,y in zip(r,s)] for r,s in zip(a,b)]
def pf(a):return a[0][1]*a[2][3]-a[0][2]*a[1][3]+a[0][3]*a[1][2]
def inv(a):
 w=[r[:]+[Q(i==j) for j in range(4)] for i,r in enumerate(a)]
 for i in range(4):
  k=next(j for j in range(i,4) if w[j][i]);w[i],w[k]=w[k],w[i]
  f=w[i][i];w[i]=[x/f for x in w[i]]
  for j in range(4):
   if j!=i:f=w[j][i];w[j]=[x-f*y for x,y in zip(w[j],w[i])]
 return [r[4:] for r in w]
cost=singular=0
m=sk((2,-1,0,1,3,2)); n=sk((1,0,3,1,-2,4))
for v in product((-1,0,1),repeat=6):
 a=sk(v); A=pf(a)
 coeff=(pf(add(add(a,m,-1),n,-1))-pf(add(add(a,m),n,-1))-pf(add(add(a,m,-1),n))+pf(add(add(a,m),n)))/4
 if A:
  R=inv(a);rm=mul(R,m);rn=mul(R,n)
  assert coeff==A*(tr(rm)*tr(rn)/4-tr(mul(rm,rn))/2)
  cost+=1
 else:
  assert coeff==pf(add(m,n))-pf(m)-pf(n)
  singular+=1
for a,b,c in product(range(1,5),range(-9,10),range(1,5)):
 if a*c<b*b:continue
 for g,f in product(range(-2,3),repeat=2):
  lhs=a*g*g+2*b*g*f+c*f*f
  assert lhs-g*g*(a-Q(b*b,c))==c*(f+Q(b*g,c))**2>=0
  cost+=1
print(f'{cost} exact invertible marked-Pfaffian and Schur-margin checks, {singular} exact undivided singular-chart mixed coefficients')
