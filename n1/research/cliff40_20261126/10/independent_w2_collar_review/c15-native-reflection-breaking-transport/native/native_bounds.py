from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
s=(p/'source.py').read_text().split('import mpmath as mp')[0]
s=s.replace('edge=ix((0,1,0,0));end=ix((0,2,0,0))',
'ep=[ix(v) for v in ((0,1,0,0),(0,2,0,0),(0,1,1,0),(0,2,1,0),(3,4,3,3),(3,5,3,3),(3,4,4,3),(3,5,4,3),(3,1,1,3),(3,2,1,3),(3,1,0,3),(3,2,0,3),(3,3,3,4),(3,3,3,5),(3,3,3,1),(3,3,3,2))]')
s=s.replace('E=np.zeros((N,4,3,24));E[[edge,end]]=np.eye(24).reshape(2,4,3,24)','E=np.zeros((N,4,3,192));E[ep]=np.eye(192).reshape(16,4,3,192)')
exec(compile(s,'<literal AP 198-RHS>','exec'))
e1=((0,1,0,0),1);e2=((0,1,1,0),1);e3=((3,4,3,3),1);e4=((3,4,4,3),1);c=((3,1,1,3),1);d=((3,1,0,3),1)
def hop(w,a):return tuple((v+(j==a))%6 for j,v in enumerate(w))
fc={e:set() for e in (e1,e2,e3,e4,c,d)}
for w,a,b in ((w,a,b) for w in product(range(6),repeat=4) for a in range(4) for b in range(a+1,4)):
  es={(w,a),(hop(w,a),b),(hop(w,b),a),(w,b)}
  for e in fc:
    if e in es:fc[e].add((w,a,b))
assert len(set(ep))==16 and all(len(v)==6 for v in fc.values())
assert len(fc[c]&fc[d])==1 and not (fc[c]|fc[d])&(fc[e1]|fc[e2]|fc[e3]|fc[e4])
assert all(a==1 and w[3] in (0,3) and w[1]%3==1 for w,a in fc)
zz=tuple(v[ep].reshape(192,198) for v in x)
Zl=Z[ep].reshape(192,198)
AA=range(48);BB=range(48,96);CC=range(96,144);DD=range(96);Q0=range(192,198)
def gp(rr,ii):
 rr=rr.astype(object);ii=ii.astype(object)
 G=rr.T@rr+ii.T@ii;H=rr.T@ii-ii.T@rr
 for _ in range(6):G,H=G@G-H@H,G@H+H@G
 assert all(z==0 for z in np.diag(H))
 return sum(map(int,np.diag(G)))
def ex(J,K):return tuple(v[np.ix_(list(J),list(K))] for v in zz)
eps=F(1,10**10)/F(1295,2592)
GG=range(144,192);old=range(144)
spec=[(GG,AA),(GG,BB),(GG,CC),(GG,old),(GG,GG),(GG,Q0)]
for j,k in spec:
    m=Zl[np.ix_(j,k)]
    print(j,k,np.linalg.norm(m,2),np.linalg.norm(m,'fro'),flush=True)
from collections import defaultdict
for edge in (((3,3,3,4),3),((3,3,3,1),3)):fc[edge]=set()
new=set(list(fc)[-2:])
for w,a,b in ((w,a,b) for w in product(range(6),repeat=4) for a in range(4) for b in range(a+1,4)):
 e={(w,a),(hop(w,a),b),(hop(w,b),a),(w,b)}
 for f in new&e: fc[f].add((w,a,b))
for f in new:
 assert all(not (fc[f]&fc[g]) for g in fc if g!=f)
def certify(j,k,a):
 a=F(a);rr,ii=ex(j,k)
 assert F(gp(rr,ii),dd**128)<(a-eps)**128
def fro(j,k,a,twice=False):
 a=F(a); rr,ii=ex(j,k); ss=F(sum(int(v)**2 for z in [rr,ii] for v in z.flat),dd**2)
 assert (2 if twice else 1)*ss<(a-2*eps)**2
for j,k,a in [(GG,AA,'.00182'),(GG,BB,'.0247'),(GG,CC,'.00551'),(GG,old,'.0248'),(GG,GG,'.276')]:
 certify(j,k,a)
fro(GG,old,'.08160')
fro(GG,Q0,'.01382',True)
g0=range(144,168);g1=range(168,192)
m=Zl[np.ix_(g0,g1)]
print('G cross',np.linalg.norm(m,2),np.linalg.norm(m,'fro'),flush=True)
# Reciprocal cross is fixed by gamma5-Hermiticity
for t in ['.0004','.001','.005','.01','.02','.03']:
 a=F(t)
 rr,ii=ex(g0,g1)
 if F(gp(rr,ii),dd**128)<(a-eps)**128:
   print('exact G cross <=',t);break
print('exact cross tests PASS')
