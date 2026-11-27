from fractions import Fraction as Q
from math import factorial,comb
from collections import defaultdict,Counter
from itertools import product
from native48_pilot import R,w
import json
m=4*16**4; d=max(len(r) for r,g in zip(R,w) if g)
assert d==99 and max(abs(k) for r,g in zip(R,w) if g for k in r.values())==1 and sum(map(abs,w))<5
def eps(N):
 n=N+1
 return Q(n**3,factorial(n))/(1-Q((n+1)**2,n**3))
def budget(N):
 e=eps(N); a=d*10**8*e; b=m*10**8*e; tv=2*m*e
 U=d+1; W=m+1
 T=U+U**2;Tk=U+2*U**2
 dt=(1+2*U)*a; dtk=(1+4*U)*a
 diff=lambda point,size:point+2*tv*size
 return 5*(diff(dtk,Tk)+diff(dt*W+T*b,T*W)+W*diff(dt,T)+T*diff(b,W))
N=next(n for n in range(20,100) if budget(n)<Q(1,10**12))
D=(N+1)*(N+2)*(2*N+3)//6
def mon(n):
 if not n:return [(0,0,0,0)]
 return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n+1-a) for c in range(n+1-a-b)]
def M(p,q):
 a=[u+v for u,v in zip(p,q)]
 if any(v%2 for v in a):return Q()
 h=sum(a)//2
 f=lambda n:Q(factorial(n),factorial(n//2))
 z=Q(1,4**h*factorial(h+1))
 for n in a:z*=f(n)
 return z
def matrix(X,Y):
 n=len(X)
 return [[sum(X[i][r]*Y[r][j] for r in range(n)) for j in range(n)] for i in range(n)]
def jet4(G,D,K):
 H=[[G[i][j]*D[j] for j in range(len(D))] for i in range(len(D))]
 Hd=[[H[i][j]*K[j] for j in range(len(D))] for i in range(len(D))]
 H2=matrix(H,H);H3=matrix(H2,H)
 Q0=matrix(H3,G)
 a,b,c=(matrix(v,G) for v in (matrix(matrix(Hd,H),H),matrix(matrix(H,Hd),H),matrix(H2,Hd)))
 return Q0,[[a[i][j]+b[i][j]+c[i][j] for j in range(len(D))] for i in range(len(D))]
def c4(N=6):
 basis=[x for n in range(N+1) for x in mon(n)]
 P=defaultdict(list)
 for a in basis:P[tuple(j%2 for j in a)].append(a)
 Z=Zk=H=Hk=Q()
 for group in P.values():
  K=list(map(sum,group))
  Ds=[]
  for a in group:
   q=Q(1)
   for j in a:q/=factorial(j)
   Ds.append(q)
  G=[[M(a,b) for b in group] for a in group]
  S,Sk=jet4(G,Ds,K)
  idx={x:i for i,x in enumerate(group)}
  for i,a in enumerate(group):
   n=K[i]; coeff=(-1)**n*Ds[i]
   Z+=coeff*S[i][i];Zk+=coeff*(Sk[i][i]+n*S[i][i])
   # Rotate the head polynomial monomial. q_right is quaternion ∂R=J,
   # J e.g. (-x1,x0,-x3,x2). The even s coefficient receives
   # one second derivative, or two first derivatives of the same parity.
   h={a:-n}
   for j in range(4):
    if a[j]>=2:
     b=list(a);b[j]-=2;b[j^1]+=2;b=tuple(b)
     h[b]=h.get(b,0)+a[j]*(a[j]-1)
    if j%2==0 and a[j] and a[j+1]:
     h[a]-=2*a[j]*a[j+1]
   for b,n2 in h.items():
    j=idx[b];c=coeff*n2
    H+=c*S[i][j];Hk+=c*(Sk[i][j]+n*S[i][j])
 return H/Z,(Hk-H*Zk/Z)/Z
h,f=c4()
assert Q('0.049')<f<Q('0.051')
print(json.dumps(dict(total_edges=m,full_probe_row0_marks=len(R[0]),max_active_mark_count=d,
 minimal_degree_in_conservative_error_gate=N,edge_harmonic_rank_bound=D,
 hypothetically_exact_full_tensor_projected_response_error=str(budget(N)),strict_error_below='1e-12',
 ordinary_time_slice_edge_cut=16**3,
 c4_native_boundary_induced_replay=dict(degree=6,hessian=str(h),flow=str(f),descriptive=[float(h),float(f)]),
 full_tensor_not_executed=True),indent=2))
