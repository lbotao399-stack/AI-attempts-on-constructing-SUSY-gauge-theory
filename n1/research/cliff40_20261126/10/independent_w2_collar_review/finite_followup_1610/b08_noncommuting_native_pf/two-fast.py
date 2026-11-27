from exact_n6 import *
from functools import lru_cache
def green3(d):
 sums=[Q.zero]*4
 for t,x,y,z in product(tm,sp,sp,sp):
  c=[t,x,y,z]
  a=cv(4)-sum(c,Q.zero)
  den=a*a+sum((Q.one-e*e for e in c),Q.zero)
  wt=a/den
  for ax in range(3):
   if d[ax]:wt*=c[ax+1]
  sums[0]+=wt
  for ax in range(3):
   if d[ax]:
    w=d[ax]*(Q.one-c[ax+1]*c[ax+1])/den
    for ax2 in range(3):
     if ax2!=ax and d[ax2]:w*=c[ax2+1]
    sums[ax+1]+=w
 co=[Q.to_sympy(v/Q(6**4)) for v in sums]
 assert all(v.is_Rational for v in co)
 return s.kronecker_product(co[0]*s.eye(4)+sum((co[j]*G[j] for j in range(1,4)),s.zeros(4)),s.eye(3))
green3=lru_cache(None)(green3)
def build():
 sites=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
 n=len(sites)*12
 D=s.BlockMatrix([[green3(tuple(i-j for i,j in zip(x,y))) for y in sites] for x in sites]).as_explicit()
 c=s.kronecker_product(s.eye(4),s.kronecker_product(C,s.eye(3)))
 g=D*c.inv();assert g==-g.T
 def blocks(axis,q):
  u,k,d=signed_block(axis,ad(q)-s.eye(3),1)
  U=s.zeros(n,12); U[:12,:]=u[:12,:];U[12*axis:12*(axis+1),:]=u[12:,:]
  return U,k,U*k*U.T
 q1=(s.Rational(3,5),s.Rational(4,5),0,0)
 q2=(s.Rational(1,3),0,s.Rational(2,3),s.Rational(2,3))
 assert ad(q1)*ad(q2)!=ad(q2)*ad(q1)
 u1,k1,d1=blocks(1,q1);u2,k2,d2=blocks(2,q2)
 V=s.Matrix.hstack(u1,u2); J=s.diag(k1,k2)
 # Woodbury never inverts the rank-deficient update J.
 # Work in exact Gaussian rationals in SymPy's field backend.
 z=V.T*g*V
 box=(s.eye(24)+J*z)
 from sympy.polys.matrices import DomainMatrix
 def domain(a): return DomainMatrix.from_Matrix(a.applyfunc(s.expand)).convert_to(s.QQ_I)
 def inv(a): return domain(a).inv().to_Matrix()
 def det(a):
  m0=domain(a); return m0.domain.to_sympy(m0.det())
 def pfq(a):
  dm=domain(a); M=dm.to_list(); L=len(M); v=dm.domain.one
  for i in range(0,L,2):
   j=next((j for j in range(i+1,L) if M[i][j]),None)
   if j is None:return s.Integer(0)
   if j!=i+1:
    M[i+1],M[j]=M[j],M[i+1]
    for row in M: row[i+1],row[j]=row[j],row[i+1]
    v=-v
   t=M[i][i+1];v*=t
   for k in range(i+2,L):
    for l in range(k+1,L):
     M[k][l]-=(M[i][k]*M[i+1][l]-M[i][l]*M[i+1][k])/t
     M[l][k]=-M[k][l]
  return dm.domain.to_sympy(v)
 L=inv(box)
 # pf(A_background)/pf(A_center) >0 by unchanged AP lines.
 bg=det(box); assert bg>0
 ub,_,_=blocks(3,(1,0,0,0))
 # 12×12 update data directly from restricted Woodbury.
 t0=ub.T*g*ub
 Z=s.Matrix(t0-(ub.T*g*V)*L*J*(V.T*g*ub)).applyfunc(s.expand);assert Z==-Z.T
 ss=s.eye(12)
 def a(j):
  t=s.Rational(j,11);w=(1-t*t)/(1+t*t);r=2*t/(1+t*t);
  return (w,r*s.Rational(3,5),r*s.Rational(4,5),0)
 points=[]
 for j in (0,1,2,3,5,7,8,11):
  q=a(j)
  u,k,d=blocks(3,q);assert u==ub
  r=pfq(s.BlockMatrix([[Z,ss],[-ss,k]]).as_explicit())
  Uall=s.Matrix.hstack(V,u); Jall=s.diag(J,k)
  dd=det(s.eye(36)+Jall*(Uall.T*g*Uall))
  assert r>0 and s.expand(dd-r*r*bg)==0
  points.append(dict(j=j,ratio_dec=str(r.evalf(10))))
  print("anchor",j,file=sys.stderr,flush=True)
 print(json.dumps(dict(mass=0,active_lattice_sites=[0,36,6,1],fixed_noncommuting_spatial_links=[1,2],updated_axis=3,verified=points,min_ratio_tested=min(float(x["ratio_dec"]) for x in points),pivot_green_source="exact 1296-mode native AP Fourier + rank<=24 Woodbury",generic_archive=False,sampler=False)))
if __name__=="__main__":build()
