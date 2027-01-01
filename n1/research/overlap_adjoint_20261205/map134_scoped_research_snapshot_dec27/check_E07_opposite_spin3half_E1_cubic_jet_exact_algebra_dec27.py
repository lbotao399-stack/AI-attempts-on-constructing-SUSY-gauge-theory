# Exact algebra for E07 opposite-chirality spin3/2 finite cubic jet.
import sympy as s,itertools as it
from collections import Counter
I=s.I
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
sig=[-I*p for p in P]+[s.eye(2)]
ep=[s.zeros(4)for j in range(3)];em=[s.zeros(4)for j in range(3)]
for j in range(3):
 k,l=(j+1)%3,(j+2)%3
 for e in (ep,em):e[j][3,j]=1;e[j][j,3]=-1
 ep[j][k,l]=1;ep[j][l,k]=-1
 em[j][k,l]=-1;em[j][l,k]=1
for j in range(3):
 for l in range(4):
  assert I*P[j]*sig[l]==sum((ep[j][m,l]*sig[m]for m in range(4)),s.zeros(2))
  assert sig[l]*(-I*P[j])==-sum((em[j][m,l]*sig[m]for m in range(4)),s.zeros(2))
assert sum((e.T*e for e in em),s.zeros(4))==3*s.eye(4)
# Exact projected entry A_13 (indices zero-based 0,2).
cc={}
for mu in range(4):
 for j in range(3):
  m=3*int((mu,j)==(0,2))-sum(em[2][0,n]*em[j][mu,n]for n in range(4))
  if m:cc[mu,j]=m
assert cc=={(0,2):2,(2,0):1,(3,1):1},cc
# Parity reduction of all 3*4*4*4*4 entries.
H=s.symbols('h0:4');U=s.symbols('u0:4');r,t0,t1=s.symbols('R T0 T1')
got=0
for (mu,i),m in cc.items():
 for j,l,la,n,k in it.product(range(3),range(4),range(4),range(4),range(4)):
  v=m*ep[j][mu,l]*ep[j][n,la]*em[i][k,la]
  if not v:continue
  if l==1:
   if n==k:got+=v*H[la]*U[n]*t1
  elif (n==l and k==1)or(n==1 and k==l):
   got+=v*H[la]*U[l]*U[1]*(t0 if l==0 else r)
Pexpr=-2*H[0]*U[1]-2*H[1]*U[0]+2*H[2]*U[3]+2*H[3]*U[2]-H[0]*U[3]+H[1]*U[2]+H[2]*U[1]-H[3]*U[0]-H[0]*U[2]+H[1]*U[3]-H[2]*U[0]+H[3]*U[1]
want=2*(H[2]+H[3])*U[0]*U[1]*t0-(H[0]+H[3])*U[2]*U[1]*r-(H[0]+H[2])*U[3]*U[1]*r+t1*Pexpr
assert s.expand(got-want)==0
# Differentiation formal independent s_i,c_i; W exponent derivative tracked by numerator powers.
sn=s.symbols('s0:4');co=s.symbols('c0:4');a=[1-q for q in co];W=1+2*sum(a[i]*a[j]for i in range(4)for j in range(i+1,4))
B0=sum(a[1:]);B1=a[0]+a[2]+a[3];u0=sn[0]**2;u1=sn[1]**2
R=-15*u0*B0**2*B1+3*W*co[0]*B0*B1+6*W*u0*B0-W**2*co[0]
T0=R+2*co[0]*W*(3*B0*B1-W)+W**2*B1
T1=u1*R+co[1]*W*(3*u0*B0**2-W*co[0]*B0)
def diff(f,i):return s.diff(f,sn[i])*co[i]-s.diff(f,co[i])*sn[i]
for l in range(4):
 n=sn[l];p=s.Rational(-1,2)
 for i in [0,0,1]:
  n=s.expand(diff(n,i)*W+p*n*diff(W,i));p-=1
 assert p==s.Rational(-7,2)
 expct=[sn[0]*sn[1]*T0,T1,sn[2]*sn[1]*R,sn[3]*sn[1]*R][l]
 assert s.expand(n-expct)==0,l
print('Exact Pauli/eta, trace projection, parity polynomial and 4 differentiated numerators PASS')
traces=Counter()
for pm in it.permutations(range(4)):
 inv=sum(pm[i]>pm[j]for i in range(4)for j in range(i+1,4))
 for signs in it.product([-1,1],repeat=4):
  if s.prod(signs)!=(-1)**inv:continue
  ts=[]
  for k in (1,2,3):
   t=0
   for i in range(4):
    p=i;v=1
    for j in range(k):v*=signs[p];p=pm[p]
    if p==i:t+=v
   ts.append(t)
  traces[tuple(ts)]+=1
sum1=sum3=0
for (a,b,c),m in traces.items():
 ch=s.Rational(a*(a*a-b-4),4);sum1+=m*ch*a;sum3+=m*ch*s.Rational(a**3+3*a*b+2*c,6)
assert sum(traces.values())==192 and sum1==0 and sum3==192
print('192 exact proper H4 character counts PASS: Hom(V,Sym1)=0, Hom(V,Sym3)=1')
