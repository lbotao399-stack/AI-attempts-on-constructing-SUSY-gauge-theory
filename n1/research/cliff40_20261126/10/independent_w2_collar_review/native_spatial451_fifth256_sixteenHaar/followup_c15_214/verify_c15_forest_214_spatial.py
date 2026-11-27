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
allowed={x for x in sites if x[1] in (1,4) and x not in sv and sh(x,1) not in sv and (x,1) not in bad}
extra=[x for x in sorted(allowed) if (x[0]+x[2]+x[3])%2==0]
extras={(x,1) for x in extra}
assert len(extra)==214
assert all(len(p&extras)<=1 and (not p&extras or not p&star) for p in pp)
assert len({x for x,k in extras for x in (x,sh(x,k))})==428
assert sum(bool(e&extras) for e in pp)==6*len(extra)
for slab in (1,4):
 A={x for x in allowed if x[1]==slab}
 E=[x for x in extra if x[1]==slab]
 nb={x:[y for j in (0,2,3) for y in (sh(x,j),tuple((u-(i==j))%6 for i,u in enumerate(x))) if y in A] for x in E}
 mate={}
 def aug(x,seen):
  for y in nb[x]:
   if y in seen: continue
   seen.add(y)
   if y not in mate or aug(mate[y],seen):
    mate[y]=x
    return True
  return False
 for x in E:aug(x,set())
 assert len(A)==214 and len(E)==len(mate)==107 and len(A)-len(mate)==107

# Independent rooted forest geometry. All intercell links are outside it.
fore=set()
for c in product((0,3),repeat=4):
 for w in product((-1,0,1),repeat=4):
  if not any(w):continue
  x=tuple((u+v)%6 for u,v in zip(c,w))
  j=next(i for i,u in enumerate(w) if u)
  y=tuple((u-(i==j))%6 for i,u in enumerate(x))
  fore.add((x if w[j]<0 else y,j))
assert len(fore)==1280 and not fore & (extras|star)
assert all(not(p&extras) or len([x for x,j in p if j==0 and x[0]==1]) in (0,2) for p in pp)
assert not sv & {x for x,j in extras for x in (x,sh(x,j))}
k=4*(14+2*len(extra))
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
combined=[F(0)]*221
for name,pin,charge in (
 ('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238',1),
 ('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3',-1)):
 src=(d/name).read_bytes();assert sha256(src).hexdigest()==pin; src=src.decode()
 src=src.replace('inds=[ix[(t,)+x] for t in (1,2) for x in sites]','inds=[ix[(t,)+x] for t in (1,2) for x in sites]+[ix[x] for x in extra]+[ix[hop(x,1)] for x in extra]')
 src=src.replace('N,4,56',f'N,4,{k}').replace('error*72*8','error*72*43')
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
  a=int(i>=14); s=1 if i<7 or 14<=i<14+len(extra) else -1; r=slice(4*i,4*i+4)
  U[r,:],V[r,:]=left(*pairs(I+s*g[a],None),U[r,:],V[r,:])
  U[:,r],V[:,r]=right(U[:,r],V[:,r],*pairs(I-s*g[a],None))
 S=2**20
 div=4*scale//S;assert div*S==4*scale and div>0
 U=(U+div//2)//div; V=(V+div//2)//div
 assert max(abs(U).max(),abs(V).max()) <= S//4
 assert k*S*S < 2**53 and (4*k+1)*k*(S//4)**2 <2**63
 Gq=mm(U.T,U)+mm(V.T,V); Kq=mm(U.T,V)-mm(V.T,U)
 a=F(202,1000)
 z=(a*a*S*S).__floor__()
 pad=(F(2,10000)*S*S).__floor__()
 Y=np.eye(k,dtype='int64')*(z-pad)-Gq
 T=np.linalg.cholesky((Y-1j*Kq)/float(S*S))
 L,M=np.rint(T.real*S).astype('int64'),np.rint(T.imag*S).astype('int64')
 assert max(abs(L).max(),abs(M).max())<=S//4
 rr=Y-(mm(L,L.T)+mm(M,M.T));ii=-Kq-(mm(M,L.T)-mm(L,M.T))
 assert max((abs(rr)+abs(ii)).sum(axis=1))<pad
 assert a+F(k,S)+err <F(205,1000),err
 dg=Gq.diagonal()
 for i,j,ax,slot in [(i,i+7,0,i) for i in range(7)]+[(i,i+214,1,i-7) for i in range(14,228)]:
  cols=list(range(4*i,4*i+4))+list(range(4*j,4*j+4))
  f2=F(sum(int(dg[c]) for c in cols),S*S)
  assert f2<F(4,100)
  se=F(85,S)+3*err
  f2+=(F(2,5)+se)*se
  combined[slot]+=(2 if charge==1 else 1)*f2
  def ctr(u,v,h):
   a,b=pairs(h,None);r=slice(4*u,4*u+4);c=slice(4*v,4*v+4)
   return int(np.trace(H[r,c]@a-J[r,c]@b))
  tr=F(ctr(j,i,I-g[ax])+ctr(i,j,I+g[ax]),2*scale)
  signed=tr*(-1 if ax else charge)
  assert 0<signed-4*err<signed+4*err<F(1,20),(slot,signed,err)
 print('strict root, leaf and spatial common-lift certificate',name,flush=True)
 del env,H,J,U,V,L,M,Gq,Kq,rr,ii,Y,T
print('all color sum bounds root/leaf/spatial max/sum',float(combined[0]),float(max(combined[1:7])),float(max(combined[7:])),float(sum(combined[7:])),flush=True)

def es(x):
 y=sum(x**j/factorial(j) for j in range(48))
 return y,y+x**48/factorial(48)/(1-x/49)
assert combined[0]<F(115,1000)
assert max(combined[1:7])<F(79,1000)
assert max(combined[7:])<F(6,100)
assert sum(combined[7:])<F(915,100)
eps=F(1,10**8)
assert 4*6**4-len(fore)-len(star)-len(extras)==3683
assert es(2*8*6*3683*eps)[1]<F(1005,1000)
assert (2*eps)**3<F(1,10**23)
gap=F(59,100)
h0,h1,hS,hmax=F(115,1000)/gap,F(79,1000)/gap,F(915,100)/gap,F(6,100)/gap
smin=48-2*hmax
mean=F(3)/smin*es(F(3,10)/smin)[1]
assert mean*F(1005,1000)*(1+F(7,10**5)/F(348,1000))/(1-(F(7,10**5)+F(1,10**30))/F(348,1000))<F(64,1000)
L=[]
for r,l in ((F(140,1000),F(187,1000)),(F(124,1000),F(151,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 L.append(1/es(F(138,1000)+(F(1,10)+h0)*r+6*(F(1,10)+h1)*l+hS*F(64,1000))[1])
assert L[0]>F(237,1000) and L[1]>F(251,1000)
sup=es(h0+6*h1+F(64,1000)*hS)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
assert sup<F(1083,100)
Alo=F(345,1000)*L[0]*F(1265,1000)/F(1001,1000)
Clo=F(429,1000)*L[1]*F(1265,1000)/F(1001,1000)
assert Alo/(Alo+F(656,1000)*sup)>F(143,10000)
assert F(572,1000)*sup/(F(572,1000)*sup+Clo)<F(979,1000)
p=F(25,1000)
assert 1/(1-(p/2)**2)<F(101,100)**2
q=2880*(F(101,100)*p)**3/3*es(F(3,10)/smin)[1]
assert comb(214,14)*q**14*sup/(Alo+Clo)<F(7,1000)
assert p-3*eps>F(249,10000)
print('PASS maximal clean axis1 roster 214; .0143<p<.979; at least 201 physical chords on >99.3%')
