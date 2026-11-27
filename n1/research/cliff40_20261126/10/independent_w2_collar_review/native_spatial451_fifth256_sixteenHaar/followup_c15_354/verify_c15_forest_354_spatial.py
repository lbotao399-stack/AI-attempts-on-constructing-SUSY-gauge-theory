import numpy as np, warnings
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product,combinations
from math import factorial,comb
d=Path(__file__).resolve().parent
def sh(x,k):return tuple((u+(j==k))%6 for j,u in enumerate(x))
sites=list(product(range(6),repeat=4))
ss=[(0,0,0)]+[tuple(t%6 if a==j else 0 for a in range(3)) for j in range(3) for t in (-1,1)]
star={((1,)+v,0) for v in ss}
sv={x for a,k in star for x in (a,sh(a,k))}
pp=[{(x,a),(x,b),(sh(x,a),b),(sh(x,b),a)} for x in sites for a,b in combinations(range(4),2)]
bad=set.union(*(x for x in pp if x&star))
import json
extra=[(tuple(x),a) for x,a in json.loads((d/'c15_forest_354_roster.json').read_text())]
extras=set(extra)
n=len(extra)
assert n==len(extras)==354
assert all(a in (1,2,3) and x[a] in (1,4) for x,a in extra)
assert all(len(p&extras)<=1 and (not p&extras or not p&star) for p in pp)
assert len({x for x,k in extras for x in (x,sh(x,k))})==2*n
assert sum(bool(e&extras) for e in pp)==6*n
assert not sv & {x for x,j in extras for x in (x,sh(x,j))}
assert all(not(p&extras) or len([x for x,j in p if j==0 and x[0]==1]) in (0,2) for p in pp)
# Independent integer dual cover for all allowed three spatial axes.
E=[(x,a) for x in sites for a in (1,2,3) if x[a] in (1,4) and x not in sv and sh(x,a) not in sv and (x,a) not in bad]
idx={e:i for i,e in enumerate(E)}
assert extras<=set(E)
rows=[{(x,a) for a in (1,2,3)} | {(tuple((u-(j==a))%6 for j,u in enumerate(x)),a) for a in (1,2,3)} for x in sites]+pp
rows=[sorted(idx[e] for e in row if e in idx) for row in rows]
rows=[row for row in rows if len(row)>1]
dual=json.loads((d/'c15_forest_354_dual.json').read_text())
assert len({i for i,w in dual})==len(dual) and all(0<=i<len(rows) and type(w) is int and w>0 for i,w in dual)
cover=[0]*len(E)
for i,w in dual:
 for j in rows[i]:cover[j]+=w
assert min(cover)>=1000 and sum(w for i,w in dual)==354000
k=4*(14+2*n)
def mm(A,B):
 A=np.asarray(A,dtype='float64');B=np.asarray(B,dtype='float64')
 # Precision warning from backend is not used. Independently verify input
 # and output finiteness, magnitude and integer exactness on this path.
 with np.errstate(all='ignore'):C=A@B
 assert np.isfinite(C).all() and np.max(np.abs(C))<2**53
 Z=C.astype('int64')
 assert np.array_equal(C,Z)
 return Z
def pairs(A,D):
 a=np.asarray(A.real,'int64');b=np.asarray(A.imag,'int64')
 return a,b
combined=[F(0)]*(7+n)
cross=[F(0)]*7
ts=F(0)
for name,pin,charge in (
 ('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238',1),
 ('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3',-1)):
 src=(d/name).read_bytes();assert sha256(src).hexdigest()==pin; src=src.decode()
 src=src.replace('inds=[ix[(t,)+x] for t in (1,2) for x in sites]','inds=[ix[(t,)+x] for t in (1,2) for x in sites]+[ix[x] for x,j in extra]+[ix[hop(x,j)] for x,j in extra]')
 src=src.replace('N,4,56',f'N,4,{k}').replace('error*72*8','error*72*54')
 old='X=Y-(R.reshape(N*4,C*4)@np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1))).reshape(Y.shape)'
 assert old in src
 src=src.replace(old,'X=Y-np.einsum("ik,kj->ij",R.reshape(N*4,C*4),np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1)),optimize=False).reshape(Y.shape)\nassert np.isfinite(X).all()')
 src=src[:src.index('# Exact integer Gram trace bound')]
 with np.errstate(all='raise'):
  env={'extra':extra,'hop':sh}
  exec(compile(src,name,'exec'),env)
 err=env['mat_err']; scale=env['scale']; I,g=env['I'],env['gam']
 H=env['XR'][env['inds']].reshape(k,k)
 J=env['XI'][env['inds']].reshape(k,k)
 U=H.copy(); V=J.copy()
 def left(a,b,u,v):return a@u-b@v,a@v+b@u
 def right(u,v,a,b):return u@a-v@b,u@b+v@a
 assert 64*scale <2**63
 for i in range(k//4):
  a=0 if i<14 else extra[(i-14)%n][1]; s=1 if i<7 or 14<=i<14+n else -1; r=slice(4*i,4*i+4)
  U[r,:],V[r,:]=left(*pairs(I+s*g[a],None),U[r,:],V[r,:])
  U[:,r],V[:,r]=right(U[:,r],V[:,r],*pairs(I-s*g[a],None))
 S=2**20
 div=4*scale//S;assert div*S==4*scale and div>0
 U=(U+div//2)//div; V=(V+div//2)//div
 assert max(abs(U).max(),abs(V).max()) <= S//2
 assert k*S*S < 2**53 and (4*k+1)*k*(S//2)**2 <2**63
 Gq=mm(U.T,U)+mm(V.T,V); Kq=mm(U.T,V)-mm(V.T,U)
 a=F(305,1000)
 z=(a*a*S*S).__floor__()
 pad=(F(15,10000)*S*S).__floor__()
 Y=np.eye(k,dtype='int64')*(z-pad)-Gq
 T=np.linalg.cholesky((Y-1j*Kq)/float(S*S))
 L,M=np.rint(T.real*S).astype('int64'),np.rint(T.imag*S).astype('int64')
 assert max(abs(L).max(),abs(M).max())<=S//2
 rr=Y-(mm(L,L.T)+mm(M,M.T));ii=-Kq-(mm(M,L.T)-mm(L,M.T))
 assert max((abs(rr)+abs(ii)).sum(axis=1))<pad
 assert a+F(k,S)+err <F(308,1000),err
 update=(2 if charge==1 else 1)
 for side in (0,1):
  if side==0: A,B=U[56:,:56],V[56:,:56]
  else: A,B=U[:56,56:].T,V[:56,56:].T
  assert A.shape==(k-56,56) and B.shape==A.shape
  G=mm(A.T,A)+mm(B.T,B)
  K=mm(A.T,B)-mm(B.T,A)
  a=F(129,1000); e=F(1,10000)
  Y=np.eye(56,dtype='int64')*((a*a*S*S).__floor__()-(e*S*S).__floor__())-G
  T=np.linalg.cholesky((Y-1j*K)/float(S*S))
  L,M=np.rint(T.real*S).astype('int64'),np.rint(T.imag*S).astype('int64')
  rr=Y-(mm(L,L.T)+mm(M,M.T));ii=-K-(mm(M,L.T)-mm(L,M.T))
  assert np.max((abs(rr)+abs(ii)).sum(axis=1))<(e*S*S).__floor__()
  assert a+F(285,S)+err<F(13,100)
  # Component Frobenius shape <=k*8 complex entries (one temporal link).
  if side==0:
   for i in range(7):
    cols=list(range(4*i,4*i+4))+list(range(4*(i+7),4*(i+8)))
    v=F(sum(int(G[c,c]) for c in cols),S*S)
    assert v <F(3,100)
    er=F(108,S)+3*err
    cross[i]+=update*(v+(F(7,20)+er)*er)
  else:
   v=F(sum(map(int,np.diag(G))),S*S)
   assert v<F(16,100)
   er=F(285,S)+8*err
   ts+=update*(v+(F(4,5)+er)*er)
 dg=Gq.diagonal()
 for i,j,ax,slot in [(i,i+7,0,i) for i in range(7)]+[(14+i,14+n+i,ax,7+i) for i,(x,ax) in enumerate(extra)]:
  cols=list(range(4*i,4*i+4))+list(range(4*j,4*j+4))
  f2=F(sum(int(dg[c]) for c in cols),S*S)
  assert f2<F(10,100)
  se=F(108,S)+3*err
  f2+=(F(2,3)+se)*se
  combined[slot]+=(2 if charge==1 else 1)*f2
  def ctr(u,v,h):
   a,b=pairs(h,None);r=slice(4*u,4*u+4);c=slice(4*v,4*v+4)
   return int(np.trace(H[r,c]@a-J[r,c]@b))
  tr=F(ctr(j,i,I-g[ax])+ctr(i,j,I+g[ax]),2*scale)
  signed=tr*(-1 if ax else charge)
  assert 0<signed-4*err<signed+4*err<F(1,20),(slot,signed,err)
 print('strict root, leaf and spatial common-lift certificate',name,flush=True)
 del env,H,J,U,V,L,M,Gq,Kq,rr,ii,Y,T
print('cross',list(map(float,cross)),'TS',float(ts),flush=True)
print('all color sum bounds root/leaf/spatial max/sum',float(combined[0]),float(max(combined[1:7])),float(max(combined[7:])),float(sum(combined[7:])),flush=True)

def es(x):
 l=sum(x**j/factorial(j) for j in range(48))
 return l,l+x**48/factorial(48)/(1-x/49)
eps=F(1,10**8)
assert len(extras)==354 and len(star)==7 and 4*6**4-1280-len(star)-len(extras)==3543
assert es(2*8*6*3543*eps)[1]<F(1005,1000)
assert (2*eps)**3<F(1,10**23)
# Whole spatial Schur factor cancels exactly in both bounds.
assert cross[0]<F(26,1000) and sum(cross[1:])<F(405,1000) and max(cross[1:])<F(81,1000)
assert ts<F(432,1000)
dt,ds=F(776,1000),F(384,1000)
r=F(23,100)
assert 4*F(13,100)**2/(dt*ds)<r
g=F(575,100)
assert (g*dt*ds*(1-r))**2>4*F(432,1000)
t=F(235,1000)
a0,a1,aS=F(26,1000),F(81,1000),F(405,1000)
assert 40-2*a1*g/t>36
root_mean=F(85,1000);leaf_mean=F(122,1000)
assert F(3)/(6*(8*F(36,44))*(1-F(3,56))-2*a0*g/t)<root_mean
assert F(3,28)+F(128,28**2)*root_mean<leaf_mean
Y=a0*root_mean+aS*leaf_mean
h0,h1=F(102,1000)/dt,F(285,10000)/dt
pref=es(g*t/2+g*Y/(2*t)+h0+6*h1)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
L=[]
for r,l,b,p in ((F(140,1000),F(187,1000),F(284,1000),F(345,1000)),(F(124,1000),F(151,1000),F(256,1000),F(429,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 assert a0*r+aS*l<b*b
 L.append(p/es(F(138,1000)+(F(1,10)+h0)*r+6*(F(1,10)+h1)*l+g*b)[1]*F(1265,1000)/F(1001,1000))
assert F(757,1000)**2>F(572,1000) and F(810,1000)**2>F(656,1000)
assert L[0]/(L[0]+F(810,1000)*pref)>F(96,10000)
assert F(757,1000)*pref/(F(757,1000)*pref+L[1])<F(985,1000)
# Separate exact moderate-defect mass witness, paying crude global lift only here.
assert combined[0]<F(126,1000) and max(combined[1:7])<F(108,1000)
assert max(combined[7:])<F(102,1000) and sum(combined[7:])<F(2759,100)
h0,h1,hS,hm=F(126,1000)/ds,F(108,1000)/ds,F(2759,100)/ds,F(102,1000)/ds
smin=48-2*hm
assert F(3)/smin*es(F(3,10)/smin)[1]*F(1005,1000)*(1+F(7,10**5)/F(348,1000))/(1-(F(7,10**5)+F(1,10**30))/F(348,1000)) < F(64,1000)
Ls=F(0)
for r,l,p in ((F(140,1000),F(187,1000),F(345,1000)),(F(124,1000),F(151,1000),F(429,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 Ls+=p/es(F(138,1000)+(F(1,10)+h0)*r+6*(F(1,10)+h1)*l+F(64,1000)*hS)[1]*F(1265,1000)/F(1001,1000)
sup=es(h0+6*h1+F(64,1000)*hS)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
p=F(25,1000)
assert 1/(1-(p/2)**2)<F(101,100)**2
q=2880*(F(101,100)*p)**3/3*es(F(3,10)/smin)[1]
assert comb(354,26)*q**26*sup/Ls<F(36,10000)
assert p-3*eps>F(249,10000)
print('PASS exactly maximal three-spatial-axis clean intercell 354; .0096<p<.985; at least 329 chords on >99.64%')
