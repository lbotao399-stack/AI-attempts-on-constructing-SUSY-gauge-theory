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
arr=json.loads((d/'c15_forest_506_roles.json').read_text())
base={(tuple(x),a) for x,a in arr[0]};new={(tuple(x),a) for x,a in arr[1]}
assert len(base)==316 and len(new)==190 and not new&base
assert len(arr[0])==len(base) and len(arr[1])==len(new)
extra=sorted(base)
extras=base|new
extra=list(extra)+sorted(new)
n=len(extra)
assert n==len(extras)==506
assert all(a in (1,2,3) and x[a] in (1,4) for x,a in extra)
assert all(len(p&base)<=1 and len(p&new)<=1 and (not p&extras or not p&star) for p in pp)
assert len({x for x,k in extras for x in (x,sh(x,k))})==2*n
assert not sv & {x for x,j in extras for x in (x,sh(x,j))}
assert all(not(p&extras) or len([x for x,j in p if j==0 and x[0]==1]) in (0,2) for p in pp)
nbr={e:[] for e in new}
for face in pp:
 if face&new and face&base:
  nbr[next(iter(face&new))].append(next(iter(face&base)))
assert [sum(len(ne)==j for ne in nbr.values()) for j in range(7)]==[4,132,27,23,4,0,0]
assert len(set(e for ne in nbr.values() for e in ne))==sum(map(len,nbr.values()))
assert all(sum(e in p for p in pp)==6 for e in extras)
# Exact native pair forms, including faces that cross the T temporal layer.
Q=[tuple(int(i==j) for i in range(4)) for j in range(4)]
I,T=Q[:2]
def conj(x):return (x[0],-x[1],-x[2],-x[3])
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def realP(face,bound):
 q=I
 for e,plus in face:
  x,j=e;u=bound.get(e,T if j==0 and x[0]==1 else I)
  q=mul(q,u if plus else conj(u))
 return q[0]
dimer_e=((0,1,0,0),1)
dimer_f=((5,1,0,0),1)

lcount={e:0 for e in extras}; shared={}; private={}
for x in sites:
 for a,b in combinations(range(4),2):
  face=[((x,a),True),((sh(x,a),b),True),((sh(x,b),a),False),((x,b),False)]
  v={e for e,sg in face}
  if not v&extras:continue
  u=list(v&extras)
  assert not v&star and 1<=len(u)<=2
  if len(u)==1:
   R=u[0]
   assert [realP(face,{R:q}) for q in Q]==[1,0,0,0]
   lcount[R]+=1;private[R]=v
  else:
   R=next(e for e in u if e in new);S=next(e for e in u if e in base)
   J=[[realP(face,{R:r,S:s}) for s in Q] for r in Q]
   assert [r[0] for r in J]==[1,0,0,0]
   assert [[sum(J[z][i]*J[z][j] for z in range(4)) for j in range(4)] for i in range(4)]==[[int(i==j) for j in range(4)] for i in range(4)]
   shared[(R,S)]=v
assert all(lcount[R]==6-len(nbr[R]) for R in new)
assert all(lcount[S] in (5,6) for S in base)
marks={e:private[e] for e in base}
marks.update({e:(shared[(e,nbr[e][0])] if nbr[e] else private[e]) for e in new})
assert len({frozenset(face) for face in marks.values()})==506
assert all((face&extras)=={e} for e,face in marks.items() if e in base)
assert all((face&new)=={e} and len(face&base)==bool(nbr[e]) for e,face in marks.items() if e in new)
k=4*(14+2*n)
assert 2*2903**2>k*k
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
newTS=F(0);oldTS=F(0); degreeTS=[F(0)]*5; degreeLeaf=[F(0)]*5; ttg=[[[F(0)]*7 for j in range(5)] for r in range(2)]; stsite=[F(0)]*n;maxTSlocal=[F(0)]*n;rowSpatial=[F(0)]*n
cross=[F(0)]*7
ts=F(0)
for name,pin,charge in (
 ('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238',1),
 ('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3',-1)):
 src=(d/name).read_bytes();assert sha256(src).hexdigest()==pin; src=src.decode()
 src=src.replace('inds=[ix[(t,)+x] for t in (1,2) for x in sites]','inds=[ix[(t,)+x] for t in (1,2) for x in sites]+[ix[x] for x,j in extra]+[ix[hop(x,j)] for x,j in extra]')
 src=src.replace('N,4,56',f'N,4,{k}').replace('error*72*8','error*72*65')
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
 S=2**21
 div=4*scale//S;assert div*S==4*scale and div>0
 U=(U+div//2)//div; V=(V+div//2)//div
 assert max(abs(U).max(),abs(V).max()) <= S//2
 assert k*(S//2)**2 < 2**53 and 10*k*S*S <2**63
 Gq=mm(U.T,U)+mm(V.T,V); Kq=mm(U.T,V)-mm(V.T,U)
 a=F(4352,10000)
 z=(a*a*S*S).__floor__()
 pad=(F(85,100000)*S*S).__floor__()
 Y=np.eye(k,dtype='int64')*(z-pad)-Gq
 T=np.linalg.cholesky((Y-1j*Kq)/float(S*S))
 L,M=np.rint(T.real*S).astype('int64'),np.rint(T.imag*S).astype('int64')
 assert max(abs(L).max(),abs(M).max())<=S//2
 rr=Y-(mm(L,L.T)+mm(M,M.T));ii=-Kq-(mm(M,L.T)-mm(L,M.T))
 assert int(max(abs(rr).max(),abs(ii).max()))*2*k<2**63
 assert max((abs(rr)+abs(ii)).sum(axis=1))<pad
 assert a+F(2903,S)+err <F(437,1000),err
 # Independent actual SS inverse gate; do not use whole-hop norm for spatial mixed term.
 Z0,Z1=U[56:,56:],V[56:,56:]
 GG=mm(Z0.T,Z0)+mm(Z1.T,Z1);KK=mm(Z0.T,Z1)-mm(Z1.T,Z0)
 ss=F(431,1000);sspad=(F(85,100000)*S*S).__floor__()
 Z=np.eye(k-56,dtype='int64')*((ss*ss*S*S).__floor__()-sspad)-GG
 Cc=np.linalg.cholesky((Z-1j*KK)/float(S*S))
 C0,C1=np.rint(Cc.real*S).astype('int64'),np.rint(Cc.imag*S).astype('int64')
 assert max(abs(C0).max(),abs(C1).max())<=S//2
 zr=Z-(mm(C0,C0.T)+mm(C1,C1.T));zi=-KK-(mm(C1,C0.T)-mm(C0,C1.T))
 assert int(max(abs(zr).max(),abs(zi).max()))*2*k<2**63
 assert np.max((abs(zr)+abs(zi)).sum(axis=1))<sspad
 assert ss+F(2903,S)+err<F(4325,10000)
 del Z0,Z1,GG,KK,Z,Cc,C0,C1,zr,zi
 update=(2 if charge==1 else 1)
 for side in (0,1):
  if side==0: A,B=U[56:,:56],V[56:,:56]
  else: A,B=U[:56,56:].T,V[:56,56:].T
  assert A.shape==(k-56,56) and B.shape==A.shape
  G=mm(A.T,A)+mm(B.T,B)
  K=mm(A.T,B)-mm(B.T,A)
  a=F(1535,10000); e=F(1,10000)
  Y=np.eye(56,dtype='int64')*((a*a*S*S).__floor__()-(e*S*S).__floor__())-G
  T=np.linalg.cholesky((Y-1j*K)/float(S*S))
  L,M=np.rint(T.real*S).astype('int64'),np.rint(T.imag*S).astype('int64')
  rr=Y-(mm(L,L.T)+mm(M,M.T));ii=-K-(mm(M,L.T)-mm(L,M.T))
  assert np.max((abs(rr)+abs(ii)).sum(axis=1))<(e*S*S).__floor__()
  assert a+F(337,S)+err<F(154,1000)
  # Component Frobenius shape <=k*8 complex entries (one temporal link).
  if side==0:
   for i in range(7):
    cols=list(range(4*i,4*i+4))+list(range(4*(i+7),4*(i+8)))
    v=F(sum(int(G[c,c]) for c in cols),S*S)
    assert v <F(5,100)
    er=F(129,S)+3*err
    cross[i]+=update*(v+(F(9,20)+er)*er)
  else:
   v=F(sum(map(int,np.diag(G))),S*S)
   assert v<F(25,100)
   er=F(337,S)+8*err
   ts+=update*(v+(F(1)+er)*er)
 # Certificates for the actual spatial coupling in the mixed Schur factor.
 rr=mm(U,U.T).diagonal()+mm(V,V.T).diagonal()
 color=(2 if charge==1 else 1)
 oldcols=[]; newcols=[]; dcols=[[] for j in range(5)]; lcols=[[] for j in range(5)]
 lb_d={l:len(ne) for _,ne in nbr.items() for l in ne}
 def subF(A,B):
  v=F(sum(int(x)**2 for x in A.ravel())+sum(int(x)**2 for x in B.ravel()),S*S)
  return v
 for i,(x,e) in enumerate(extra):
  j=14+i; ell=j+n
  sl=list(range(4*j,4*j+4))+list(range(4*ell,4*ell+4))
  if (x,e) in new: newcols+=sl;dcols[len(nbr[(x,e)])]+=sl
  else: oldcols+=sl;lcols[lb_d.get((x,e),0)]+=sl
  b=subF(U[:56,sl],V[:56,sl])
  assert b<F(7,1000)
  ee=F(15,S)+3*err
  maxTSlocal[i]+=color*(b+(F(17,100)+ee)*ee)
  r=F(sum(int(rr[j]) for j in sl),S*S)
  assert r<F(12,100)
  ee=F(129,S)+3*err
  rowSpatial[i]+=color*(r+(F(7,10)+ee)*ee)
 for degree,cols in enumerate(dcols):
  b=subF(U[:56,cols],V[:56,cols])
  assert b<F(90,1000)
  errb=F(1+__import__('math').isqrt(28*len(cols)),S)+8*err
  degreeTS[degree]+=color*(b+(F(60,100)+errb)*errb)
 for degree,cols in enumerate(lcols):
  b=subF(U[:56,cols],V[:56,cols])
  assert b<F(65,1000)
  errb=F(1+__import__('math').isqrt(28*len(cols)),S)+8*err
  degreeLeaf[degree]+=color*(b+(F(52,100)+errb)*errb)
 for role,arrange in enumerate((lcols,dcols)):
  for j,cols in enumerate(arrange):
   for t in range(7):
    tcols=list(range(4*t,4*t+4))+list(range(4*(t+7),4*(t+8)))
    vv=subF(U[np.ix_(cols,tcols)],V[np.ix_(cols,tcols)])
    ee=F(1+__import__('math').isqrt(4*len(cols)),S)+3*err
    assert vv<F(4,100)
    ttg[role][j][t]+=color*(vv+(F(2,5)+ee)*ee)
 for i,e in enumerate(extra):
  j=14+i;ell=j+n
  rows=list(range(4*j,4*j+4))+list(range(4*ell,4*ell+4))
  v=subF(U[rows,:56],V[rows,:56])
  ee=F(15,S)+3*err
  assert v<F(7,1000)
  stsite[i]+=color*(v+(F(17,100)+ee)*ee)
 b=subF(U[:56,newcols],V[:56,newcols])
 assert b<F(128,1000)
 ee=F(280,S)+8*err
 newTS+=color*(b+(F(72,100)+ee)*ee)
 b=subF(U[:56,oldcols],V[:56,oldcols])
 assert b<F(115,1000)
 ee=F(329,S)+8*err
 oldTS+=color*(b+(F(69,100)+ee)*ee)
 dg=Gq.diagonal()
 for i,j,ax,slot in [(i,i+7,0,i) for i in range(7)]+[(14+i,14+n+i,ax,7+i) for i,(x,ax) in enumerate(extra)]:
  cols=list(range(4*i,4*i+4))+list(range(4*j,4*j+4))
  f2=F(sum(int(dg[c]) for c in cols),S*S)
  assert f2<F(12,100)
  se=F(129,S)+3*err
  f2+=(F(7,10)+se)*se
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


# Reproduce outward rational bounds; units 1e-6.
D={"T":cross,"TSroot":degreeTS,"TSleaf":degreeLeaf,"G":ttg,"local":max(maxTSlocal),"localst":max(stsite),"row":max(rowSpatial),"cost": [combined[0],max(combined[1:7]),max(combined[7:]),sum(combined[7:])]}
def up(s):
 if isinstance(s,list):return [up(x) for x in s]
 if isinstance(s,dict):return {k:up(v) for k,v in s.items()}
 return (s*10**6).__ceil__()
cert=up(D)
print('outward projection data',json.dumps(cert,separators=(',',':')),flush=True)
