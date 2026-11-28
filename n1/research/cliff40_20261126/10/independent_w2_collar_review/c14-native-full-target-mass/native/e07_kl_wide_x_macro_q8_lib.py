from pathlib import Path
from functools import lru_cache
from mpmath import iv
from hashlib import sha256
import json,itertools
Q=((0,0,0,1),0)
source=Path('e07_kl_wide_x_sphere_mass4n_a1_0.py').read_text()
ss=source.split('def eval_atom')[0].replace('sphere_mass4n_fourier','directed_fourier').replace('eds=(p,r,q,x)','eds=(p,r,q,x,Q)')
exec(ss)
a0=source.index('  y,d=ed;w=nbr')
a1=source.index(' B=[[',a0)
exec('def halves_of(U, eds):\n halves=[]\n for ed in eds:\n'+source[a0:a1]+' return halves\n')
b0=source.index(' B=[['); b1=source.index(' K=iv.matrix',b0)
exec('def root_source(U):\n'+source[b0:b1]+' return B\n')
c0=source.index(' g=iv.mpc(0)');c1=source.index(' assert g.imag.a',c0)
exec('def source_contract(U,gs):\n'+source[c0:c1]+' assert g.imag.a<=0<=g.imag.b\n return g.real\n')
def km(hi,hj):
 _,dst,_,R=hi; src,_,L,_=hj
 return sum(Rv*Lv*GF[(dst,src)][a][b] for a,c,Rv in R for b,e,Lv in L if c==e)
def rhs(h,B,j):
 _,dst,_,R=h
 return sum(v*GF[(dst,orig)][a][b]*B[b*3+c][j]for a,c,v in R for b in range(4))
def lu(K, Y):
 n=len(K); m=len(Y[0]); A=[a+b for a,b in zip(K,Y)]; det=iv.mpc(1)
 for i in range(n):
  d=A[i][i];assert abs(d).a>0;det*=d
  for j in range(i+1,n):
   v=A[j][i]/d
   for k in range(i+1,n+m):A[j][k]-=v*A[i][k]
 X=[[iv.mpc(0)for _ in range(m)]for _ in range(n)]
 for i in reversed(range(n)):
  for j in range(m):X[i][j]=(A[i][n+j]-sum(A[i][k]*X[k][j]for k in range(i+1,n)))/A[i][i]
 assert det.imag.a<=0<=det.imag.b and det.real.a>0
 return X,iv.sqrt(det.real)
def cache(U):
 U=dict(U); U[Q]=I
 h0=halves_of(U,eds[:4]); assert len(h0)==32
 B=root_source(U)
 K=[[int(i==j)+km(a,b)for j,b in enumerate(h0)]for i,a in enumerate(h0)]
 Y,Pf0=lu(K,[[rhs(h,B,k)for k in range(4)]+[int(i==j)for j in range(32)]for i,h in enumerate(h0)])
 Z=[v[:4]for v in Y]; Kinv=[v[4:]for v in Y]
 @lru_cache(None)
 def base_contr(a,spin,col,j):
  h=sum(GF[(a,orig)][spin][b]*B[b*3+col][j]for b in range(4))
  return h-sum(sum(GF[(a,src)][spin][b]*v for b,c,v in L if c==col)*Z[k][j]for k,(src,_,L,_) in enumerate(h0))
 gbase=source_contract(U,base_contr)
 def atom(Qv):
  hq=halves_of({Q:Qv},(Q,)); assert len(hq)==8
  R0q=[[km(a,b)for b in hq]for a in h0]
  V=[[sum(Kinv[i][k]*R0q[k][j]for k in range(32))for j in range(8)]for i in range(32)]
  Rq0=[[km(a,b)for b in h0]for a in hq]
  S=[[int(i==j)+km(a,b)-sum(Rq0[i][k]*V[k][j]for k in range(32))for j,b in enumerate(hq)]for i,a in enumerate(hq)]
  rhsq=[[rhs(a,B,j)-sum(Rq0[i][k]*Z[k][j]for k in range(32))for j in range(4)]for i,a in enumerate(hq)]
  X,pf=lu(S,rhsq);pf*=Pf0
  U1=dict(U);U1[Q]=Qv
  C=[[sum(V[i][j]*X[j][l]for j in range(8))for l in range(4)]for i in range(32)]
  @lru_cache(None)
  def dgs(a,spin,col,j):
   return sum(sum(GF[(a,src)][spin][b]*v for b,c,v in L if c==col)*C[k][j]for k,(src,_,L,_) in enumerate(h0))-sum(sum(GF[(a,src)][spin][b]*v for b,c,v in L if c==col)*X[k][j]for k,(src,_,L,_) in enumerate(hq))
  gg=gbase+source_contract(U1,dgs)
  return pf*gg,pf
 return atom
