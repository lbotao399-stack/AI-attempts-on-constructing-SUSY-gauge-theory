from fractions import Fraction as Q
from functools import cache
from math import factorial,comb
import json,sys
F=[factorial(n) for n in range(81)]
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(x,v):return tuple(v*a for a in x)
def mul(x,y):
 a,b,c=x; d,e,f=y
 return (a*d,b*d+a*e,c*d+2*b*e+a*f)
def gram(A,B):
 d=lambda u,v:sum(a*b for a,b in zip(u,v))
 return (d(A[0],B[0]),d(A[1],B[0])+d(A[0],B[1]),d(A[2],B[0])+2*d(A[1],B[1])+d(A[0],B[2]))
def box(x,r):return x-r,x+r
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[1],-x[0]
def times(x,y):
 a=[u*v for u in x for v in y];return min(a),max(a)
def div(x,y):
 if y[0]<=0: raise ValueError("uncertified H>0; increase degree")
 return times(x,(1/y[1],1/y[0]))
def rational(x):
 if type(x) not in (int,str,Q):
  raise ValueError("encode exact inputs as JSON integers or rational strings")
 return Q(x)
def compute(k,A,B,sig,N=48):
 k=rational(k)
 if not(0<=k<=1 and type(N)==int and 24<=N<=72 and type(sig)==int and sig in (-1,1)):
  raise ValueError("require 0<=k<=1, n=24..72, native edge sign +-1")
 for X in (A,B):
  if len(X)!=3 or any(len(x)!=4 for x in X):raise ValueError("need value/ds/dss four-vector")
 A,B=[tuple(tuple(rational(x) for x in v) for v in X) for X in (A,B)]
 ga,gb,gc=gram(A,A),gram(B,B),gram(A,B)
 if max(ga[0],gb[0])>49:raise ValueError("native k=1 compact field radius exceeded")
 one=(Q(1),Q(0),Q(0)); zero=scale(one,0)
 @cache
 def gp(which,n):
  g=(add(ga,one),ga,gb,gc)[which]
  return one if n==0 else mul(g,gp(which,n-1))
 @cache
 def M(l,i):
  if (l+i)%2:return zero
  n=(l+i)//2
  x=zero
  for t in range(l%2,min(l,i)+1,2):
   u=(l-t)//2;v=(i-t)//2
   w=Q(F[l]*F[i],2**(n+u+v)*F[n+1]*F[u]*F[v]*F[t])
   x=add(x,scale(mul(mul(gp(1,u),gp(2,v)),gp(3,t)),w))
  return x
 coeff=[zero]*(N+1)
 for j in range(N//2+1):
  den=4**j*F[j]*F[j+1]
  for i in range(N-2*j+1):
   coeff[2*j+i]=add(coeff[2*j+i],scale(sumj(j,i,den,gp,M,sig,zero),Q(1,F[i])))
 h,hk=zero,zero
 for n,c in enumerate(coeff):
  h=add(h,scale(c,k**n))
  if n:hk=add(hk,scale(c,n*k**(n-1)))
 # ||W||<=15. Bounds for ||W_s||,||W_ss|| via l1 of field jets.
 L,D=(sum(abs(x) for X in (A,B) for x in X[d]) for d in (1,2))
 def rem(a,j): # n falling (n)_a, optional extra n for k differentiation
  n=N+1
  first=Q(15**(n-a),F[n-a])*n**j*k**(n-j)
  ratio=Q(15,n+1-a)*Q(n+1,n)**j*k
  assert ratio<1
  return first/(1-ratio)
 def bands(v,j):
  t0,t1,t2=(rem(a,j) for a in range(3))
  return [box(x,r) for x,r in zip(v,(t0,L*t1,D*t1+L**2*t2))]
 H,Hs,Hss=bands(h,0);Hk,Hsk,Hssk=bands(hk,1)
 # H > 0 analytically; centered exponent Jensen gives H>=1.
 H=max(H[0],Q(1)),H[1]
 xs,xk=div(Hs,H),div(Hk,H)
 xx=div(Hss,H)
 xsk=plus(div(Hsk,H),neg(times(xs,xk)))
 xss=plus(xx,neg(times(xs,xs)))
 xssk=plus(plus(div(Hssk,H),neg(times(xx,xk))),neg(times((Q(2),Q(2)),times(xs,xsk))))
 return dict(H=H,Hs=Hs,Hss=Hss,Hk=Hk,Hsk=Hsk,Hssk=Hssk,Ys=xs,Yss=xss,Yk=xk,Ysk=xsk,Yssk=xssk)
def sumj(j,i,den,gp,M,sig,z):
 for l in range(i%2,j+1,2):
  z=add(z,scale(mul(gp(0,j-l),M(l,i)),Q(comb(j,l)*(2*sig)**l,den)))
 return z
def covariance_inputs(exterior,pairs):
 """Sum joint exterior and pair log-jet boxes at SAME exterior configuration."""
 keys=('Ys','Yss','Yk','Ysk','Yssk')
 out={j:tuple(map(rational,exterior[j])) for j in keys}
 if any(len(v)!=2 or v[0]>v[1] for v in out.values()):
  raise ValueError("invalid exterior box")
 for p in pairs:
  for j in keys:out[j]=plus(out[j],p[j])
 T=plus(out['Yss'],times(out['Ys'],out['Ys']))
 Tk=plus(out['Yssk'],times((Q(2),Q(2)),times(out['Ys'],out['Ysk'])))
 return {'T':T,'Tk':Tk,'R':out['Yk'],'TR':times(T,out['Yk'])}
def response(k,means):
 """Requires caller-certified normalized SAME-LAW JOINT exterior moments."""
 if set(means)!={'T','Tk','R','TR'}:raise ValueError("no complete joint exterior moments")
 v={a:tuple(map(rational,b)) for a,b in means.items()}
 if any(len(b)!=2 or b[0]>b[1] for b in v.values()):raise ValueError("bad moment interval")
 k=rational(k)
 if not 0<=k<=1:raise ValueError("outside k domain")
 x=times((k,k),plus(plus(v['Tk'],v['TR']),neg(times(v['T'],v['R']))))
 return {'interval':x,'sign':'positive' if x[0]>0 else 'negative' if x[1]<0 else 'unknown'}
if __name__=='__main__':
 req=json.load(open(sys.argv[1]))
 if set(req)!={'k','A','B_transported','edge_sign','degree'}:raise ValueError("invalid fields")
 print(json.dumps({k:list(map(str,v)) for k,v in compute(req['k'],req['A'],req['B_transported'],req['edge_sign'],req['degree']).items()},indent=2))
