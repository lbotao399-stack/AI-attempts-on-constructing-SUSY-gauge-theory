from fractions import Fraction as F
from itertools import product
import json,sys
import sympy as s
I=s.I
C=s.Matrix([[0,0,0,1],[0,0,-1,0],[0,1,0,0],[-1,0,0,0]])
G=[s.diag(1,1,-1,-1)]
for p in [s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]:
 G.append(s.BlockMatrix([[s.zeros(2),I*p],[-I*p,s.zeros(2)]]).as_explicit())
def pf(a):
 a=s.Matrix(a);v=s.Integer(1)
 assert a==-a.T and not a.rows%2
 for k in range(0,a.rows,2):
  j=next((j for j in range(k+1,a.rows) if a[k,j]!=0),None)
  if j is None:return s.Integer(0)
  if j!=k+1:a.row_swap(j,k+1);a.col_swap(j,k+1);v=-v
  t=a[k,k+1];v=s.simplify(v*t)
  for i in range(k+2,a.rows):
   for j in range(i+1,a.rows):
    a[i,j]=s.simplify(a[i,j]-(a[k,i]*a[k+1,j]-a[k,j]*a[k+1,i])/t);a[j,i]=-a[i,j]
 return v
def common(axis):
 pp=(s.eye(4)-G[axis])/2; pm=(s.eye(4)+G[axis])/2
 assert C*pm==-(C*pp).T
 l,h=(C*pp).rank_decomposition()
 return pp,pm,s.diag(s.kronecker_product(l,s.eye(3)),s.kronecker_product(h.T,s.eye(3)))
def skew_minor(a):
 return s.BlockMatrix([[s.zeros(a.rows),a],[-a.T,s.zeros(a.cols)]]).as_explicit()
def signed_block(axis,dR,seam):
 pp,pm,u=common(axis)
 k=skew_minor(-seam*s.kronecker_product(s.eye(2),dR))
 direct=s.BlockMatrix([[s.zeros(12),-seam*s.kronecker_product(C*pp,dR)],[-seam*s.kronecker_product(C*pm,dR.T),s.zeros(12)]]).as_explicit()
 assert direct==u*k*u.T and direct==-direct.T
 return u,k,direct
def ratio(a,u,k):
 n=k.rows; assert n==12
 z=u.T*a.inv()*u
 b=s.BlockMatrix([[z,s.eye(n)],[-s.eye(n),k]]).as_explicit()
 return (-1)**(n*(n-1)//2)*pf(b)
def ad(q):
 w,x,y,z=q;v=s.Matrix([x,y,z]);r=s.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
 assert sum(a*a for a in q)==1
 return (2*w*w-1)*s.eye(3)+2*v*v.T+2*w*r
def canon(n):
 return s.diag(*(s.Matrix([[0,1],[-1,0]]) for _ in range(n//2)))
def test():
 eye=s.eye(3)
 rotations=[ad((s.Rational(3,5),s.Rational(4,5),0,0)),ad((s.Rational(1,3),s.Rational(2,3),s.Rational(2,3),0))]
 A=s.kronecker_product(s.diag(C,C),s.eye(3))*2
 assert pf(A)!=0
 nn=0
 for axis,dR in product(range(4),[r-eye for r in rotations]):
  u,k,d=signed_block(axis,dR,(-1 if axis==0 else 1))
  assert ratio(A,u,k)==pf(A+d)/pf(A)
  nn+=1
 q,k,_=signed_block(0,rotations[0]-eye,-1)
 cols=[q[:,j] for j in range(q.cols)]
 for e in s.eye(24).columnspace():
  t=s.Matrix.hstack(*(cols+[e]))
  if t.rank()>len(cols):cols.append(e)
 T=s.Matrix.hstack(*cols)
 assert T.det()!=0
 B=canon(24)
 B[0,1]=B[1,0]=0
 src=T*B*T.T
 fake=s.zeros(12);fake[0,1]=1;fake[1,0]=-1
 alt=src+q*fake*q.T
 assert pf(src)==0 and pf(alt)!=0
 assert pf(alt)*ratio(alt,q,k-fake)==pf(src+q*k*q.T)
 # Unrepairable kernel outside link support.
 B=canon(24);B[22,23]=B[23,22]=0; src=T*B*T.T
 assert pf(src)==pf(src+q*k*q.T)==0
 print(json.dumps(dict(exact_rational_adjoint_updates=nn,all_four_axes=True,AP_seam=True,rank=12,orientation_ratio=True,synthetic_singular_pivot_bridge=True,untouched_kernel_refused=True,physical_full_field_solve=False)))
if __name__=="__main__":test()
