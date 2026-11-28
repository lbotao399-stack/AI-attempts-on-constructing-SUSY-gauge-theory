import sys;sys.set_int_max_str_digits(100000)
import json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import factorial as f,comb
from functools import lru_cache
path=Path('ifa34-b130-tripath/receipt.json');R=json.loads(path.read_text())
v,a,b,c=map(tuple,R['chain']); rows=R['even_rows']
assert R['original_native_primitives']==113 and R['original_total_unit_marks']==3
def plus(*ps):
 out=[Q(0)]*max(map(len,ps),default=1)
 for p in ps:
  for i,x in enumerate(p):out[i]+=x
 return out
def sc(p,k):return [a*k for a in p]
def cv(a,b):
 out=[Q(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):out[i+j]+=x*y
 return out
def du(a,b):
 return cv(a[0],b[0]),plus(cv(a[1],b[0]),cv(a[0],b[1]))
def ds(a,p):return cv(a[0],p),cv(a[1],p)
def da(*D):return tuple(plus(*p)for p in zip(*D))
coef=lambda n:Q(1,4**n*f(n)*f(n+1))
def poly(A,N,co,k=1,d=0):
 S=[Q(0)];T=[Q(0)];P=[Q(1)]
 for i in range(d,N+1):
  cc=co(i)*Q(f(i),f(i-d));S=plus(S,sc(P,cc));T=plus(T,sc(P,cc*i*k));P=cv(P,A)
 return S,T
nf=28; ne=40
one=[Q(1)],[Q(0)]; r2=[Q(1),0,Q(-1)]
def unary(q):
 net=R['bare_net'][str(q)]
 D=poly([0,net],ne,lambda n:Q(1,f(n)))
 for r in rows:
  if r['dynamic']!=[list(q)] or r['marked_static']:continue
  h=r['fixed_sum'];sgn=r['coefficient'][str(q)]
  D=du(D,poly([1+h*h,2*h*sgn],nf,coef,2))
 return D
H0=[50,14]
J=[poly(H0,nf,coef,2),ds(poly(H0,nf,coef,2,1),[Q(2)]),da(ds(poly(H0,nf,coef,2,1),[-40,-6]),ds(poly(H0,nf,coef,2,2),sc(r2,Q(4,3)))),ds(poly(H0,nf,coef,2,2),[Q(8,3)])]
J=[du(q,unary(c)) for q in J]
@lru_cache(None)
def mu(i):
 if i%2:return Q(0)
 if i==0:return Q(1)
 return Q(i-1,i+2)*mu(i-2)
@lru_cache(None)
def xi(i,h):return sum((-1)**j*comb(h,j)*mu(i+2*j)for j in range(h+1))
def mom(d,l):
 if l==0:return Q(1,d+1)
 if l==1:return Q(1,d+2)
 if l==2:return (Q(3,d+3)-Q(1,d+1))/2
 raise AssertionError
def move(J,B,l):
 CP=[[Q(1)]];DP=[[Q(1)]];RP=[[Q(1)]]
 for _ in range(nf):
  CP.append(cv(CP[-1],[B*B+2,2*B]));DP.append(cv(DP[-1],[2*B,2]));RP.append(cv(RP[-1],r2))
 @lru_cache(None)
 def tap(k,h):return tuple(sum(p_i*xi(i+k,h)for i,p_i in enumerate(P))for P in J)
 V=[Q(0)];K=[Q(0)]
 for n in range(nf+1):
  for d in range(l,n+1,2):
   p=(d-l)//2;q=(d+l)//2
   for k in range(n-d+1):
    b=n-d-k
    w=coef(n)*Q(f(n)*2**d,f(d)*f(k)*f(b))*mom(d,l)
    Z0,K0=tap(k,q)
    pol=cv(cv(CP[b],DP[k]),RP[p])
    V=plus(V,sc(pol,w*Z0));K=plus(K,sc(pol,w*(K0+2*n*Z0)))
 return V,K
for child,parent in [(c,b),(b,a),(a,v)]:
 edge=[r for r in rows if set(map(tuple,r['dynamic']))=={parent,child}]
 assert len(edge)==1 and not edge[0]['marked_static'] and set(edge[0]['coefficient'].values())=={1}
 H=edge[0]['fixed_sum']
 J=[move(J0,H,l)for J0,l in zip(J,[0,1,0,2])]
 if parent!=v:J=[du(J0,unary(parent))for J0 in J]
# Uniform relative-to-true-Z bound for each of six actual physical jets;
# not a coefficientwise x approaching pole at |u|=1 estimate.
tailF=max(4*Q((2*(nf+1)+1)*64**(nf+1-d)*f(nf+1),4**(nf+1)*f(nf+1)*f(nf+2)*f(nf+1-d))for d in range(3))
tailE=2*Q((ne+1)*3**(ne+1),f(ne+1))
err=Q(10**9)*(64*tailF+100*tailE)
assert 0<err<Q(1,10**6)
# |raw_true-raw_poly|<=err*Z_true gives outward bounds via degree-exact evaluations.
def ev(P,x):return sum(y*x**i for i,y in enumerate(P))
def run(u,t2,t1): # t1 = r*P1; t2=r²*P2
 Y=[[ev(p,u)for p in x]for x in J]
 flat=Y[0]+[x*t1 for x in Y[1]]+[a+b*t2 for a,b in zip(Y[2],Y[3])]
 pad=flat[0]*err/(1-err)
 raw=[(x-pad,x+pad)for x in flat]
 return dict(ZKT=[list(map(float,x))for x in raw],J_interval=[float(z) for z in ()])
out=[]
for pose,t1,t2 in [('plus',Q(4,5),Q(16,25)),('minus',-Q(4,5),Q(16,25)),('orth',0,Q(-8,25))]:
 e=run(Q(3,5),t2,t1); e['pose']=pose;out.append(e)
assert out[0]['ZKT'][2][0]>0>out[1]['ZKT'][2][1]
assert out[0]['ZKT'][4][0]>out[2]['ZKT'][4][1],out
print(json.dumps(dict(order=['Z/K','S/M first harmonic','U/T isotropic','U/T quadrupole'],coefficients=[[[str(y)for y in p]for p in x]for x in J],relative_physical_tail_bound=str(err),controls=out,source_sha=sha256(path.read_bytes()).hexdigest()),indent=2))
