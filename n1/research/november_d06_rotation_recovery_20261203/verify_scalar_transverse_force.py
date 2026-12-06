from fractions import Fraction as F
from itertools import product
def mul(q,r):
 a,b,c,d=q; e,f,g,h=r
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def conj(q):return (q[0],-q[1],-q[2],-q[3])
one=(F(1),F(0),F(0),F(0))
ts=((0,1,0,0),(0,0,1,0),(0,0,0,1))
def word(U):
 z=one
 for u in U:z=mul(z,u)
 return z
qs=[one]
for j in range(3):
 v=[F(3,5),F(0),F(0),F(0)];v[j+1]=F(4,5);qs.append(tuple(v));qs.append(conj(v))
nloop=ntrace=nsplit=0
for U in product(qs,repeat=4):
 q=word(U)[0];grad=[]
 for e in range(4):
  g=[]
  for ta in ts:
   Z=list(U);Z[e]=mul(ta,U[e]);g.append(word(Z)[0])
   Z[e]=mul(ta,Z[e]);assert word(Z)[0]==-q
  assert sum(z*z for z in g)==1-q*q
  grad.append(g)
 for e in range(4):
  prev=(e-1)%4
  for a,ta in enumerate(ts):
   ad=mul(mul(U[prev],ta),conj(U[prev]))[1:]
   assert grad[e][a]==sum(x*y for x,y in zip(ad,grad[prev]))
 lap=sum(4*(-6*q*q+2*sum(x*x for x in g)) for g in grad)
 assert lap==-32*(4*q*q-1)
 assert -lap/F(32)==4*q*q-1
 nloop+=1
def mm(A,B):return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def mt(A):return [list(row) for row in zip(*A)]
def ma(A,B):return [[A[i][j]+B[i][j] for j in range(2)] for i in range(2)]
def sc(A,c):return [[c*v for v in row] for row in A]
def tr(A):return A[0][0]+A[1][1]
for p,h in product(product(range(-1,2),repeat=4),repeat=2):
 D=[list(p[:2]),list(p[2:])];H=[list(h[:2]),list(h[2:])]
 A=mm(D,mt(D)); dA=ma(mm(H,mt(D)),mm(D,mt(H)))
 I=[[1,0],[0,1]];P=ma(ma(I,sc(A,2)),sc(mm(A,A),3))
 deriv=tr(dA)+tr(ma(mm(dA,A),mm(A,dA)))+tr(ma(ma(mm(dA,mm(A,A)),mm(A,mm(dA,A))),mm(mm(A,A),dA)))
 assert deriv==2*tr(mm(mm(mt(D),P),H))
 ntrace+=1
for q,b,v,beta in product(range(-3,4),repeat=4):
 score=3*q-beta*v+b
 assert 1-q==1-F(score,3)-F(beta*v,3)+F(b,3)
 nsplit+=1
print('PASS',nloop,ntrace,nsplit,'quaternion Gauss/Casimir, trace primitive, score split checks')
