from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
s=(p/'source.py').read_text().split('import mpmath as mp')[0]
s=s.replace('edge=ix((0,1,0,0));end=ix((0,2,0,0))',
'ep=[ix(v) for v in ((0,1,0,0),(0,2,0,0),(0,1,1,0),(0,2,1,0),(3,4,3,3),(3,5,3,3),(3,4,4,3),(3,5,4,3),(3,1,1,3),(3,2,1,3),(3,1,0,3),(3,2,0,3))]')
s=s.replace('E=np.zeros((N,4,3,24));E[[edge,end]]=np.eye(24).reshape(2,4,3,24)','E=np.zeros((N,4,3,144));E[ep]=np.eye(144).reshape(12,4,3,144)')
exec(compile(s,'<literal AP 150-RHS>','exec'))
e1=((0,1,0,0),1);e2=((0,1,1,0),1);e3=((3,4,3,3),1);e4=((3,4,4,3),1);c=((3,1,1,3),1);d=((3,1,0,3),1)
def hop(w,a):return tuple((v+(j==a))%6 for j,v in enumerate(w))
fc={e:set() for e in (e1,e2,e3,e4,c,d)}
for w,a,b in ((w,a,b) for w in product(range(6),repeat=4) for a in range(4) for b in range(a+1,4)):
  es={(w,a),(hop(w,a),b),(hop(w,b),a),(w,b)}
  for e in fc:
    if e in es:fc[e].add((w,a,b))
assert len(set(ep))==12 and all(len(v)==6 for v in fc.values())
assert len(fc[c]&fc[d])==1 and not (fc[c]|fc[d])&(fc[e1]|fc[e2]|fc[e3]|fc[e4])
assert all(a==1 and w[3] in (0,3) and w[1]%3==1 for w,a in fc)
zz=tuple(v[ep].reshape(144,150) for v in x)
Zl=Z[ep].reshape(144,150)
AA=range(48);BB=range(48,96);CC=range(96,144);DD=range(96);Q0=range(144,150)
for code,j,k in (('Kca',CC,AA),('Kcb',CC,BB),('Kcd',CC,DD),('Kcc',CC,CC),('Fc',CC,Q0)):
    m=Zl[np.ix_(j,k)]
    print(code,np.linalg.norm(m,2),np.linalg.norm(m,'fro'),flush=True)

def gp(rr,ii):
 rr=rr.astype(object);ii=ii.astype(object)
 G=rr.T@rr+ii.T@ii;H=rr.T@ii-ii.T@rr
 for _ in range(6):G,H=G@G-H@H,G@H+H@G
 assert all(z==0 for z in np.diag(H))
 return sum(map(int,np.diag(G)))
def ex(J,K):return tuple(v[np.ix_(list(J),list(K))] for v in zz)
eps=F(1,10**10)/F(1295,2592)
for J,K,t in ((CC,AA,F('.00370')),(CC,BB,F('.00311')),(CC,DD,F('.00467')),(CC,CC,F('.303'))):
    a,b=ex(J,K)
    assert F(gp(a,b),dd**128)<(t-eps)**128
cF=F(sum(int(q)**2 for x0 in ex(CC,Q0) for q in x0.flat),dd**2)
assert F(141422,100000)**2>2
assert cF<(F('.0247')/F(141422,100000)-eps)**2
def trn(k):
 w,a=k;return (tuple((v+3*(j in (0,3)))%6 for j,v in enumerate(w)),a)
assert trn(e1)==d and trn(e2)==c
eta=[-1,-1,-1,1,1,1]
for t in range(6):
 assert (-1 if t==2 else 1)*eta[t]*eta[(t+1)%6]==(-1 if t==5 else 1)
print('exact original 150-RHS, coupled face incidence, AP translation and projected C norm bounds PASS')
