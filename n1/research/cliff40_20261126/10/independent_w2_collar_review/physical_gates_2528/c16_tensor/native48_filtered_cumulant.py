from fractions import Fraction as Q
from math import factorial,comb
import json
M=262144;m=99
def c(n):return Q(4*(n+1),3*2**n*factorial(n))
def B(s):
 return Q(4,3)**7*sum(Q(comb(7,a),2**a)*Q(7,2)**(s-a)/factorial(s-a) for a in range(min(7,s)+1))
K=110
b=[B(x) for x in range(K+1)]
def tails(power):
 z=[]
 # Ratio B(s+1)/B(s) <= (7/2)/(s-6), times weight. At s>=K it is <1/2.
 v=2*b[-1]*(K+5)**power
 for k in range(K-1,-1,-1):
  v+=b[k]*(k+5)**power
  z.append(v)
 return list(reversed(z))
f,g=tails(0),tails(3)
t=[]
for n in range(K):
 t.append((c(n)*f[n]**2,9*c(n)*((n+5)**3*f[n]**2+2*f[n]*g[n])))
# All endpoint-tail factors nonincreasing, use their low index values after K.
aa=2*c(K)*f[0]**2
bb=18*c(K)*((K+5)**3*f[0]**2+2*f[0]*g[0])
clip=[]
for a,d in reversed(t):
 aa+=a; bb+=d
 clip.append((aa,bb))
clip=list(reversed(clip))
S=m+m*m; Bk=m+2*m*m+S*M
C=2*m+4*m*M+8*m*m+8*m*m*M
def all_bounds(J):
 E0,E=clip[J+1]
 local_eps=2*c(J+1)*(J+2)**3
 if 10**8*local_eps>=1 or 4*M*local_eps>=Q(1,2):return None
 Mass=4*M*E0; Err=32*M*C*E
 dR=2*(Err+M*Mass)
 dQ=2*(Err+S*Mass)
 dQk=2*(Err+Bk*Mass)
 D=5*(dQk+dQ*(M+dR)+S*dR)
 return D,E0,E,local_eps
out={}
for tol in (6,9,12,15):
 J=next(j for j in range(8,33) if (a:=all_bounds(j)) and a[0]<Q(1,10**tol))
 D,E0,E,L=all_bounds(J)
 out[str(tol)]=dict(degree=J,rank=(J+1)*(J+2)*(2*J+3)//6,flow_error=float(D),flow_error_exact=str(D),
                    localized_value_error=float(E0),localized_jet_error=float(E),single_edge_uniform_jet_eps=float(L))
# Native one-negative induced C4, independently check response importance of low labels.
from native48_rational_gram_api import plus,times,neg,div
def acoef(n,p):
 x=sum(Q((n+2*k)**p,2**(n+2*k)*factorial(k)*factorial(n+k+1)) for k in range(24))
 y=Q((n+48)**p,2**(n+48)*factorial(24)*factorial(n+25))
 return x,x+2*y
def scale(x,z):return times(x,(z,z))
def C4(js):
 M=K=Q0=Qk=(Q(),Q())
 for n in js:
  a=acoef(n,0);ak=acoef(n,1)
  v=times(times(a,a),a);w=times(v,a);u=scale(times(v,ak),4)
  z=(n+1)**2*(-1)**n;j=Q(-n*(n+2),3)
  M=plus(M,scale(w,z));K=plus(K,scale(u,z))
  Q0=plus(Q0,scale(w,z*j));Qk=plus(Qk,scale(u,z*j))
 return div(plus(Qk,neg(times(div(Q0,M),K))),M)
checks={'j0_only':C4([0]),'j0_1':C4([0,1]),'j0_2':C4([0,1,2]),'drop_j1_keep_j2':C4([0,2])}
assert checks['j0_only']==(0,0) and checks['j0_1'][0]>0>checks['drop_j1_keep_j2'][1]
print(json.dumps(dict(tolerances=out,original_262144_edges=M,max_marks=m,
 native_induced_C4_label_checks={k:list(map(float,v)) for k,v in checks.items()},
 full_signed_coupled_measure=True,full_tensor_not_contracted=True),indent=2))
