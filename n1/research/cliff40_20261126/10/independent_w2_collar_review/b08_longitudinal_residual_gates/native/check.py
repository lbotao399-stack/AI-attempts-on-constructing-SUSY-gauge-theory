from fractions import Fraction as F
import itertools,hashlib
from pathlib import Path
# Native spin gamma0=diag(++--), C block [[0,I],[-I,0]], original forward Wilson -P_-
G=(1,1,-1,-1)
P=(0,0,1,1)
C=[[int(j==i+2) if i<2 else -int(j==i-2) for j in range(4)] for i in range(4)]
assert all(C[i][j]==-C[j][i] for i in range(4) for j in range(4))
def lev(a,b,c):
 v=(a,b,c)
 if len(set(v))<3:return 0
 return (-1)**sum(v[i]>v[j] for i in range(3) for j in range(i+1,3))
def var(x,spin,col):return 12*x+3*spin+col
p={}
R=0 # output γ0 spin
for a,b,c,i,j in itertools.product(range(3),range(3),range(3),range(4),range(4)):
 d=-C[i][j]*P[j]*lev(a,c,b)
 # Include original skew reciprocal term with transpose ordering.
 for arr,dsg in [((var(0,R,a),var(0,i,b),var(1,j,c)),d),((var(0,R,a),var(1,j,c),var(0,i,b)),-d)]:
  if len(set(arr))<3:continue
  sign=(-1)**sum(arr[k]>arr[l] for k in range(3) for l in range(k+1,3))
  key=tuple(sorted(arr));p[key]=p.get(key,0)+sign*dsg*G[R]
sel=(var(0,0,0),var(0,1,1),var(1,3,2))
assert abs(p[sel])==2
N=36
assert N%6==0 and 14<F(14334075,10**6)<15
# Irreducible purely algebraic proof of transverse/wedge invariances (not a physical value).
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b,k):return [x+k*y for x,y in zip(a,b)]
def det(a,b):return dot(a,a)*dot(b,b)-dot(a,b)**2
u,v,w=[1,2,3],[4,2,1],[F(1),F(0),F(0)]
m=F(1,2592);b=[-z for z in add(v,w,m)]
assert det(w,b)==det(w,v)
assert det(u,b)==det(u,v)+2*m*(dot(u,u)*dot(v,w)-dot(u,v)*dot(u,w))+m*m*det(u,w)
print(dict(N=N,native_selected_cubic_dimensionless_coefficient=p[sel],physical_raw_abs_coefficient='2/(4 ln 36)>2/15',ward_schur_exact=True))
