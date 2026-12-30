"""Infinite internal-loop p=0 literal alias q' signs via finite N48 outward scalar interval
trapezoid and rigorous one-axis strip error. Exact six symmetry reps, fixed L=3."""
import numpy as np,itertools as it,mpmath as mp,time,os,math
from pathlib import Path
N=int(os.environ.get('NINT','48'));assert N%3==0;L=3;AX=1
ns={};exec(Path('cert_q_principal_fine9_dec27.py').read_text().split('tabS=[];tabC=[]')[0],ns);R=ns['R'];up=ns['up'];down=ns['down'];PI=ns['PI']
mp.iv.dps=70;iv=mp.iv
def frac(x):return iv.mpf(x.numerator)/x.denominator
PIv=iv.mpf([frac(PI[0]).a,frac(PI[1]).b])
def box(x):return down(float(x.a)),up(float(x.b))
tabS=np.array([box(iv.sin(PIv*n/N))for n in range(2*N)]);tabC=np.array([box(iv.cos(PIv*n/N))for n in range(2*N)])
def sin(n):v=tabS[n%(2*N)];return R(v[...,0],v[...,1])
def cos(n):v=tabC[n%(2*N)];return R(v[...,0],v[...,1])
def h(n):
 s=sin(n);w=3-cos(n).sum(axis=1);return [w]+[s[:,j]for j in range(4)],(w.sq()+s.sq().sum(axis=1)).sqrt()
def eps(p):return (-1)**sum(p[i]>p[j]for i in range(5)for j in range(i+1,5))
def order(n,k,mu,nu,hin,e,hp):
 mid,em=h(n-k);theta=n-k//2;st=sin(theta);ct=cos(theta);den=e+em
 w=R(-2)*(R(1)/den.sq()+R(1)/(e*den))/(e.sq()*em)
 u={0:st[:,mu],mu+1:ct[:,mu]};v={0:st[:,nu],nu+1:ct[:,nu]}
 out=R(0)
 for a,b,d in it.product(hp,u,v):
  if len({a,b,d})<3:continue
  c,f=[i for i in range(5)if i not in [a,b,d]]
  out+=hp[a]*u[b]*v[d]*(mid[c]*hin[f]-mid[f]*hin[c])*eps([a,b,c,d,f])
 return (out*w).sum()
def calc(l):
 k=np.array(l)*(2*N//3);ans=R(0);V=N**4;t0=time.time()
 # streaming 2e5 loop points, no full O(N^4) matrix memory.
 for a in range(0,V,200000):
  flat=np.arange(a,min(a+200000,V));n=np.array(np.unravel_index(flat,(N,)*4)).T*2+1
  hin,e=h(n);hp={0:sin(n[:,AX]),AX+1:cos(n[:,AX])}
  ans+=order(n,k,2,3,hin,e,hp)+order(n,-k,3,2,hin,e,hp)
 return ans/R(V*L),time.time()-t0
# Rigorous one-axis strip quadrature bound. e_real>=1, Re E^2(z) >= e_real^2 -12(cosh a-1)
a=iv.mpf(3)/10;ch=lambda a:(iv.exp(a)+iv.exp(-a))/2
B=12*(ch(a)-1);d=iv.sqrt(2)*(iv.exp(a)-1);emin=iv.sqrt(1-B);r=(1+d)/emin
Mord=iv.mpf(3)/2*r**2*ch(2*a)**(iv.mpf(3)/2)/emin**3;assert Mord.b<31
E=iv.mpf(8)*22/(iv.exp(a*N)-1);bound=float(up(float(E.b)));print('N',N,'strip ordered max',box(Mord),'full q per-entry error',bound,flush=True)
out=[];todo=os.environ.get('REP')
for i,j in it.product(range(2),range(1,4)):
 l=[0]*4;l[1]=i
 for a in [0,2,3][:j]:l[a]=1
 if todo and (i,j)!=tuple(map(int,todo.split(','))):continue
 q,dt=calc(l);lo=float(down(q.lo-bound));hi=float(up(q.hi+bound))
 print('rep',i,j,'k alias',l,'finite',float(q.lo),float(q.hi),'infinite interval',lo,hi,'elapsed',dt,flush=True)
 assert hi<0
 out.append([i,j,*l,float(q.lo),float(q.hi),lo,hi])
np.savez('cert_q_infinite_p0_N'+str(N)+'_'+(todo.replace(',','')if todo else 'all')+'_bounds_dec27.npz',rows=out,error=bound,N=N)
