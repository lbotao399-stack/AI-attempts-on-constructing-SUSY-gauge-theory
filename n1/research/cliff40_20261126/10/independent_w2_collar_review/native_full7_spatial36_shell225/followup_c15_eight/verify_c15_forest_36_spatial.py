from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
from math import factorial,comb
import numpy as np
import warnings
d=Path(__file__).resolve().parent
def verify(file,sha):
 p=d/file; assert sha256(p.read_bytes()).hexdigest()==sha
 return p.read_text()
verify('verify_c15_forest_free_spatial.py','b22a7174a4fabc4597d76d2265a9b7980d308cc7cffc132d99f5b6d5d90068f0')
verify('verify_c15_coarse60_haar.py','4e0a98a87d0628b252e0bb9521390f1d62b64a1a3f2bb57d9a96a8fc7e2a6203')
verify('verify_c15_paired_outer_winding.py','0a6a56202b78938dec03977140db62699b04fe8b318890dd23e049cf8cf5f4e8')
# Direct original rooted forest and free-edge plaquette incidence.
def sh(x,k,a):return tuple((m+(a if j==k else 0))%6 for j,m in enumerate(x))
roots=list(product((0,3),repeat=4));offs=list(product((-1,0,1),repeat=4))
fore=set(); covered=set()
for c in roots:
 for w in offs:
  x=tuple((a+b)%6 for a,b in zip(c,w))
  assert x not in covered;covered.add(x)
  if w==(0,0,0,0):continue
  k=next(j for j,t in enumerate(w) if t)
  y=sh(x,k,-w[k])
  assert len([j for j in range(4) if y[j]!=c[j]])+1==len([j for j in range(4) if x[j]!=c[j]])
  fore.add((x if w[k]<0 else y,k))
assert len(covered)==6**4 and len(fore)==16*80
ss=[(0,0,0)]+[tuple(t%6 if a==j else 0 for a in range(3)) for j in range(3) for t in (-1,1)]
star={((1,)+v,0) for v in ss}
extra=[(t,a,b,c) for t,a,b,c in product((0,4),(1,4),(0,2,4),(0,2,4))]
extra_edges={(x,1) for x in extra}
assert len(extra_edges)==36 and not ((star|extra_edges)&fore)
inc={v:[] for v in extra_edges}
for x in covered:
 for a,b in ((a,b) for a in range(4) for b in range(a+1,4)):
  e={(x,a),(x,b),(sh(x,a,1),b),(sh(x,b,1),a)}
  for R in (e&extra_edges): inc[R].append(frozenset(e))
assert all(len(inc[R])==6 for R in extra_edges)
assert len(set.union(*(set(v) for v in inc.values())))==216
assert all(not(e&star) for pp in inc.values() for e in pp)
assert all(all(j!=0 or x[0]!=1 for x,j in e-{R}) for R,pp in inc.items() for e in pp)
assert all(not ((x,1) in fore and x[1]==1) for x in covered)
def cmm(R,I,S,J):return R@S-I@J,R@J+I@S
warnings.simplefilter('error')
for file,sha,charge in (
 ('verify_c15_star_projected_green.py','27c85a702bb2b82fa8e807a222f95d5544c0689061c2d9e3afd77b77e35cd238',1),
 ('verify_c15_star_projected_green0.py','acaf61e49075cbd790567342622cf7e707d13296cf74980a0100d68a3eb196b3',-1)):
 src=verify(file,sha)
 src=src.replace('inds=[ix[(t,)+x] for t in (1,2) for x in sites]', 'inds=[ix[(t,)+x] for t in (1,2) for x in sites]+[ix[(t,a,b,c)] for t,a,b,c in product((0,4),(1,4),(0,2,4),(0,2,4))]+[ix[(t,a+1,b,c)] for t,a,b,c in product((0,4),(1,4),(0,2,4),(0,2,4))]')
 src=src.replace('N,4,56','N,4,344').replace('reshape(56,56)','reshape(344,344)').replace('error*72*8','error*72*19')
 old='X=Y-(R.reshape(N*4,C*4)@np.linalg.solve(S,qapply(qf,Y).reshape(C*4,-1))).reshape(Y.shape)'
 assert src.count(old)==1
 src=src.replace(old,'''rhs=qapply(qf,Y).reshape(C*4,-1)
assert all(np.isfinite(x).all() for x in (R,Y,S,rhs))
v=np.linalg.solve(S,rhs)
assert np.isfinite(v).all()
X=Y-np.einsum('ik,kj->ij',R.reshape(N*4,C*4),v,optimize=False).reshape(Y.shape)
assert np.isfinite(X).all()
''')
 src=src[:src.index('A=Hr.T@Hr')]
 en={}
 with np.errstate(all='raise'):exec(compile(src,file,'exec'),en)
 H,J=en['Hr'],en['Hi']; scale=en['scale']; err=en['mat_err']; I=en['I']; gam=en['gam']
 D=np.zeros((344,344),complex); E=D.copy()
 for k in range(86):
  a=int(k>=14); g=gam[a]; s=1 if k<7 or 14<=k<50 else -1
  D[4*k:4*k+4,4*k:4*k+4]=I+s*g
  E[4*k:4*k+4,4*k:4*k+4]=I-s*g
 def gi(x):return x.real.astype('int64'),x.imag.astype('int64')
 Dr,Di=gi(D);Er,Ei=gi(E)
 u,v=cmm(*cmm(Dr,Di,H,J),Er,Ei)
 G=u.T@u+v.T@v;K=u.T@v-v.T@u
 rows=[]
 for i,j,a in [(x,x+7,0) for x in range(7)]+[(x,x+36,1) for x in range(14,50)]:
  cols=list(range(4*i,4*i+4))+list(range(4*j,4*j+4))
  f2=F(sum(int(G[k,k]) for k in cols),(4*scale)**2)
  rows.append((float(f2+6*err+9*err**2),i))
  W=F(35,1000) if i==0 else F(74,10**4) if i>=14 else F(133,10**4)
  assert f2+6*err+9*err**2<W
  def ctr(i,j,h):
   x,y=gi(h)
   r=H[4*i:4*i+4,4*j:4*j+4];q=J[4*i:4*i+4,4*j:4*j+4]
   return int(np.trace(r@x-q@y))
  tr=F(ctr(j,i,I-gam[a])+ctr(i,j,I+gam[a]),2*scale)
  c=tr*(-1 if i>=14 else charge)
  assert 0<c-4*err<c+4*err<F(1,20), (i, c)
 assert len(rows)==43
 # Quantize the exact dyadic compressed hop to strict 64-bit integers.
 from math import ceil
 S=2**22
 div=(4*scale)//S
 assert div>0 and div*S==4*scale
 def quant(X):
  assert max(map(abs,X.ravel()))<4*scale
  return np.array((X+div//2)//div,dtype='int64')
 U,V=quant(u),quant(v)
 assert max(np.abs(U).max(),np.abs(V).max())<=S
 assert (4*344+1)*344*S*S<2**63
 Gq=U.T@U+V.T@V
 Kq=U.T@V-V.T@U
 # Propose rounded Cholesky for a deliberately stricter squared norm.
 a=F(116,1000)
 k=(a*a*S*S).__floor__()
 margin=(F(1,10000)*S*S).__floor__()
 Y=np.eye(344,dtype='int64')*(k-margin)-Gq
 T=np.linalg.cholesky((Y-1j*Kq)/float(S*S))
 L,M=np.rint(T.real*S).astype('int64'),np.rint(T.imag*S).astype('int64')
 assert max(np.abs(L).max(),np.abs(M).max())<=S
 rr=Y-(L@L.T+M@M.T)
 ii=-Kq-(M@L.T-L@M.T)
 assert max((np.abs(rr)+np.abs(ii)).sum(axis=1))<margin
 assert a+F(344,S)+err < F(117,1000)
 print('verified augmented 344×344 native spin Green and all forty-three traces',charge)

def es(x):
 l=sum(x**j/factorial(j) for j in range(30))
 return l,l+x**30/factorial(30)/(1-x/31)
eps=F(1,10**8)
assert 4*6**4-len(fore)-len(star)-len(extra_edges)==3861
assert es(2*8*6*3861*eps)[1]<F(1005,1000)
assert (2*eps)**3<F(1,10**23)
gap=1-2*F(117,1000)
h0,h1,hR=F(105,1000)/gap,F(399,10000)/gap,F(222,10000)/gap
m=F(1,10)
for r,l,L in ((F(140,1000),F(187,1000),F(526,1000)),(F(124,1000),F(151,1000),F(546,1000))):
 r=F(1006,1000)*r+F(1,1000);l=F(1006,1000)*l+F(1,1000)
 assert 1/es(F(138,1000)+(m+h0)*r+6*(m+h1)*l+36*(m+hR)*F(64,1000))[1]>L
assert F(1005,1000)*(1+F(7,10**5)/F(348,1000))/(1-(F(7,10**5)+F(1,10**30))/F(348,1000))*F(3,48)<F(64,1000)
# Integrate the quadratic exponential spatial upper via exact vMF log derivative.
exp=h0+6*h1+36*3*hR/(48-2*hR)
sup=es(exp)[1]*F(115,100)*F(1278,1000)*F(1001,1000)*F(1005,1000)
assert sup<F(248,100)
Alo=F(345,1000)*F(526,1000)*F(1265,1000)/F(1001,1000)
Clo=F(429,1000)*F(546,1000)*F(1265,1000)/F(1001,1000)
assert Alo/(Alo+F(656,1000)*sup)>F(123,1000)
assert F(572,1000)*sup/(F(572,1000)*sup+Clo)<F(828,1000)
p=F(25,1000)
assert 1/(1-(p/2)**2)<F(101,100)**2
q=2880*(F(101,100)*p)**3/3
assert sup/(Alo+Clo)*comb(36,4)*q**4<F(18,1000)
assert p-3*eps>F(249,10000)
print('PASS actual 36 free links; .123<p<.828; at least 33 physical plaquettes on >98.2%')
