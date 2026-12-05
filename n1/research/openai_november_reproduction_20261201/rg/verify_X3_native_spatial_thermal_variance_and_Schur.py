#!/usr/bin/env python3
"""Exact native spatial pole, projection and full-law integration identities."""
from itertools import product
from functools import lru_cache
from sympy import Matrix, eye, zeros, I, Rational as R, symbols, expand, diff, Poly
from sympy import kronecker_product as kron
cnt={}
def ck(k,a):
 assert bool(a),k
 cnt[k]=cnt.get(k,0)+1
g=[
 Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
 Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]])]
L1=Matrix([[0,0,0],[0,0,-1],[0,1,0]])
L2=Matrix([[0,0,1],[0,0,0],[-1,0,0]])
L3=Matrix([[0,-1,0],[1,0,0],[0,0,0]])
ws=[Matrix([1,I,0])/2**R(1,2),Matrix([1,-I,0])/2**R(1,2)]
P=kron(eye(4)[:,0],ws[0]).row_join(kron(eye(4)[:,2],ws[0]))
P=P.row_join(kron(eye(4)[:,1],ws[1])).row_join(kron(eye(4)[:,3],ws[1]))
def rot(L,t):
 sa=2*t/(1+t*t);a=2*t*t/(1+t*t)
 return eye(3)+sa*L+a*L**2
def simp(A):return A.applyfunc(expand)
for j in [0,1]:
 R0=rot([L1,L2][j],R(1,10))
 for t,u in product([R(2,19),R(1,21),R(-3,13)],[R(1,35),R(-1,27)]):
  a=R0*rot(L3,t)*rot(L2,u)
  ck("actual_noncommuting_cap_rotations",a.T*a==eye(3))
  W=-(a+a.T-R0-R0.T)/2; K=(a-a.T-R0+R0.T)/2
  ck("exact_planar_kinetic_projected_zero",simp(P.H*kron(g[j],K)*P)==zeros(4))
  f=expand((ws[0].H*W*ws[0])[0])
  ck("exact_first_mass_projected_scalar",simp(P.H*kron(eye(4),W)*P)==f*eye(4))

# Full quaternion clover evaluation on a genuine alternating z texture.
c,s,d,t,ce,se=symbols("c s d t ce se",real=True)
def Q(a,b):
 p,x,y,z=a;r,u,v,w=b
 return tuple(expand(e) for e in [p*r-x*u-y*v-z*w,p*u+x*r+y*w-z*v,p*v-x*w+y*r+z*u,p*w+x*v-y*u+z*r])
def inv(a):return (a[0],)+tuple(-u for u in a[1:])
from functools import reduce
for axis,sign in [(1,-1),(2,1)]:
 a=[c,0,0,0];a[axis]=s;ae=[ce,0,0,0];ae[axis]=se;b=(d,0,0,t)
 terms=[(a,b,inv(ae),inv(b)),(b,inv(ae),inv(b),a),(inv(a),inv(b),ae,b),(inv(b),ae,b,inv(a))]
 cs=[reduce(Q,v) for v in terms]
 vec=[sum(x[j] for x in cs) for j in range(1,4)]
 correct=[0,0,0];correct[(2-axis)]=sign*8*c*se*d*t
 # axis=1 -> direction 2; axis=2 -> direction 1.
 ck("actual_alternating_clover",all(expand(v-f)==0 for v,f in zip(vec,correct)))

# Rational temporal poles and actual periodic Fourier spatial hard neighbor.
for N in [6,12,18,36]:
 for eps in [R(1,20),R(1,31),R(2,57)]:
  d=2*eps/(1-eps**2);h=(1+eps**2)/(1-eps**2)
  mu=R(1,37*N);a1=2+mu-h;a2=2+mu+h
  shift=zeros(N)
  for j in range(N):shift[j,(j-1)%N]=-1 if j==0 else 1
  lo=(1+mu)*eye(N)-shift;hi=lo+2*eye(N)
  full=lo.row_join(d*eye(N)).col_join((d*eye(N)).row_join(hi))
  read=full.inv()[:N,:N]
  for r in [0,N//3,N//2,N-1]:
   g1=a1**(-r-1)/(1+a1**-N);g2=a2**(-r-1)/(1+a2**-N)
   ck("exact_hard_neighbor_temporal_poles",read[r,0]==(1+h)*g1/(2*h)+(h-1)*g2/(2*h))
  for eps2 in [R(1,5),R(1,17)]:
   a=1+eps2;w=[a]*(N//2)+[1/a]*(N//2);pr=R(1);u=[]
   for el in w:
    pr*=el;u.append(1/pr)
   q=Matrix.diag(*w)
   for j in range(N):q[j,(j-1)%N]-=1
   ck("exact_periodic_spatial_product_zero",pr==1 and q*Matrix(u)==zeros(N,1))
   ck("spatial_soft_product_wave_max",max(u)==1 and min(u)==a**(-N//2))
# Unequal-axis same spin-color hard-complement algebra.
for t,u in product([R(1,13),R(1,17)],[R(1,11),R(1,19)]):
 a1,a2=[2*x*x/(1+x*x) for x in [t,u]];s1,s2=[2*x/(1+x*x) for x in [t,u]]
 K=s1*L1+I*s2*L2;n=Matrix([s1,I*s2,0]);W=Matrix.diag(a2,a1,a1+a2)
 ck("exact_anisotropic_kinetic_kernel",K*n==zeros(3,1))
 ck("exact_anisotropic_hard_singular_gap",K.H*K==(s1*s1+s2*s2)*eye(3)-n*n.H)
 m=(a1+a2)/2; r=expand((n.H*W*n)[0]/(s1*s1+s2*s2))
 ck("harmonic_projected_deficit",m-r==(a1-a2)*(s1*s1-s2*s2)/(2*(s1*s1+s2*s2)))

# Gaussian exact algebra check of conditional Stein and Hessian variance formulas.
for k in range(2,6):
 x=symbols("x:"+str(k),real=True)
 xv=Matrix(x);H=eye(k)+Matrix.ones(k)/5;iv=H.inv()
 @lru_cache(None)
 def mom(inds):
  if not inds:return 1
  if len(inds)%2:return 0
  i=inds[0]
  return sum(iv[i,inds[j]]*mom(inds[1:j]+inds[j+1:]) for j in range(1,len(inds)))
 def E(expr):
  return sum(c*mom(tuple(i for i,m in enumerate(mon) for _ in range(m))) for mon,c in Poly(expand(expr),*x).terms())
 vv=Matrix([1+xi+xi**2 for xi in x]);J=vv.jacobian(x);F=sum(xi+xi**2/3 for xi in x)
 W=J.trace()-(vv.T*H*xv)[0]
 ck("Stein_score_has_zero_mean",E(W)==0)
 ck("Stein_covariance_exact",E(F*W)==-E(sum(vv[i]*diff(F,x[i]) for i in range(k))))
 ck("Stein_Hessian_square_exact",E(W**2)==E((J*J).trace()+(vv.T*H*vv)[0]))
print(cnt,"total",sum(cnt.values()))
