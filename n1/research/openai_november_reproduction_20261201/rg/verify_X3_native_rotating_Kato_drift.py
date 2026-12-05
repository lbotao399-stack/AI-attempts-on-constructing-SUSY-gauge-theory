#!/usr/bin/env python3
"""Independent exact controls for native full-gap, AP drift arithmetic, and Kato geometry."""
from itertools import product
from sympy import Matrix, eye, zeros, I, Rational as R, symbols, expand
count={}
def ck(k,a):
 assert bool(a),k
 count[k]=count.get(k,0)+1
g=[
 Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
 Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
 Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
 Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
L1=Matrix([[0,0,0],[0,0,-1],[0,1,0]])
L2=Matrix([[0,0,1],[0,0,0],[-1,0,0]])
x,y=symbols("q1 q2",real=True)
for s in [-1,1]:
 L=L1+s*I*L2; v=Matrix([1,s*I,0]); z=I*x-s*y
 ck("planar_nilpotent_order_3",L**3==zeros(3) and L**2!=zeros(3))
 ck("only_extremal_color_kernel",L*v==zeros(3,1) and L.rank()==2)
 ck("planar_symbol_determinant",expand((z*eye(3)+L).det()-z**3)==0)
 ck("limiting_W_exact_one_half",(-L1**2-L2**2)*v==v)
for i in [0,1]:
 for j in [2,3]:
  ck("actual_transverse_anticommutation",g[i]*g[j]+g[j]*g[i]==zeros(4))
for D in [(-1,1),(1,1),(0,3),(-2,5),(3,4)]:
 u=R(*D)
 for v in [R(0),R(1,7),R(-1,2)]:
  if u==v==0: continue
  # Nilpotent exact inverses on both planar spin sectors off origin.
  for s in [-1,1]:
   z=I*u-s*v; L=L1+s*I*L2
   check=(z*eye(3)+L)*(eye(3)/z-L/z**2+L**2/z**3)
   ck("off_axis_exact_inverse",check.applyfunc(expand)==eye(3))

def prod(seq):
 x=1
 for y in seq:x*=y
 return x
for N in [6,8,12,18,36]:
 for eps in [R(1,29),R(2,73),R(1,17)]:
  sequences=[
     [1+eps]*N,
     [1+eps if j%2==0 else 1-eps for j in range(N)],
     [1+eps if j<N//2 else 1/(1+eps) for j in range(N)],
     [1 if j in (0,N//3) else 1+eps for j in range(N)]]
  ck("arithmetic_mean_zero_not_log_mean",sum(sequences[1])==N
       and prod(sequences[1])==(1-eps**2)**(N//2))
  ck("exact_log_mean_zero_split",prod(sequences[2])==1 and sequences[2][0]>1)
  for a in sequences:
   A=Matrix.diag(*a)
   for t in range(N):
    j=(t-1)%N;A[t,j]+=1 if t==0 else -1
   inv=prod(R(1)/x for x in a)
   for s in [0,N//3,N-1]:
    col=zeros(N,1)
    for r in range(N):
     t=(s+r)%N
     d=prod(R(1)/a[(s+j)%N] for j in range(r+1))
     col[t]=(-1 if s+r>=N else 1)*d/(1+inv)
    target=zeros(N,1);target[s]=1
    ck("exact_AP_drifting_full_inverse_column",A*col==target)
   T=N//3
   if a==sequences[2]:
    ck("zero_log_mean_macro_screen_exact",prod(R(1)/a[j] for j in range(T+1))/(1+inv)
      ==R(1,2)*(1+eps)**(-T-1))
# Actual one-particle two-slice recurrence positive matrices need not commute.
for B,C,Bp,Cp in [(R(3,2),R(1,3),R(5,4),R(-2,5)),(R(7,8),R(3,7),R(9,8),R(1,7))]:
 def M(B,C):return Matrix([[1/B,-C/B],[-C/B,B+C*C/B]])
 A,B1=M(B,C),M(Bp,Cp)
 ck("two_native_M_positive",A[0,0]>0 and B1[0,0]>0 and A.det()>0 and B1.det()>0)
 ck("two_native_M_noncommuting",A*B1!=B1*A)
 for k in [1,2,3,10]:
  P=A**k*(B1**k)
  tr=P.trace(); det=P.det()
  ck("two_block_native_monodromy_spectrum",tr>0 and det>0 and tr*tr>=4*det)
  ck("two_block_AP_no_minus_one",(eye(2)+P).det()>0)
# Rank-one moving subspaces: geometric loss is quadratic, with exact polar factor.
for c,s in [(R(3,5),R(4,5)),(R(5,13),R(12,13)),(R(99,101),R(20,101))]:
 P=Matrix([1,0]);N=Matrix([c,s])
 A=(N.T*P)[0];leak=(P.T*(eye(2)-N*N.T)*P)[0]
 ck("Kato_local_overlap_exact",1-A*A==leak and leak==s*s)
 ck("Kato_polar_local_loss",A>0 and 1-A==leak/(1+c))
 for j in [1,2,6,36]:
  ck("Kato_product_loss_exact",A**(2*j)==(1-leak)**j)
print(count,"total",sum(count.values()))
