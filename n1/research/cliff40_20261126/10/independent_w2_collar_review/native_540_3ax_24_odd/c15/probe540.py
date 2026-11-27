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
roles=json.loads((Path(__file__).parent/'candidate_roles.json').read_text())
old,new,cut=[{(tuple(x),k) for x,k in role} for role in roles]
extra=sorted(old)+sorted(new)+sorted(cut)
n=len(extra); es=set(extra)
assert n==len(es)==540 and all(k in (1,2,3) and x[k] in (1,4) for x,k in es)
assert len({x for x,k in es for x in (x,sh(x,k))})==2*n
assert not sv & {x for x,k in es for x in (x,sh(x,k))}
assert all(len(f&es)<=2 and not(f&es and f&star) and not(f&cut and f&(old|new)) for f in pp)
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
 src=src.replace('N,4,56',f'N,4,{k}').replace('error*72*8','error*72*67')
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
 assert max(abs(U).max(),abs(V).max()) <= S
 assert k*S*S < 2**53 and 10*k*S*S <2**63

 Hq=(U+1j*V)/float(S)
 for label,A in [('full',Hq),('TS',Hq[:56,56:]),('ST',Hq[56:,:56]),('SS',Hq[56:,56:])]:
  v=np.exp(1j*np.linspace(0,31,A.shape[1]));v/=np.linalg.norm(v)
  for _ in range(45):
   w=np.einsum('ij,j->i',A,v,optimize=False);v=np.einsum('ij,i->j',A.conj(),w,optimize=False);v/=np.linalg.norm(v)
  print(charge,label,np.linalg.norm(np.einsum('ij,j->i',A,v,optimize=False)),flush=True)
 C=np.sum(np.abs(Hq)**2,axis=0).reshape(-1,4).sum(axis=1)
 t=C[:7]+C[7:14];s1=C[14:14+n]+C[14+n:]
 C=np.sum(np.abs(Hq[:56,56:])**2,axis=0).reshape(-1,4).sum(axis=1)
 ts=C[:n]+C[n:]
 C=np.sum(np.abs(Hq[56:,:56])**2,axis=0).reshape(-1,4).sum(axis=1)
 st=C[:7]+C[7:14]
 print('cut ST weights', [sum(ts[i] for i,e in enumerate(extra) if e in cut)],flush=True)
 print('native Frob quantiles' ,t[0],max(t[1:]),max(s1),sum(s1), 'TS base/new/sup',sum(ts[i] for i,e in enumerate(extra) if e in old),sum(ts[i] for i,e in enumerate(extra) if e in new),max(ts),'ST root/leaf/sum',st[0],max(st[1:]),sum(st[1:]),flush=True)
 del Hq,A,env,H,J,U,V
