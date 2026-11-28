from pathlib import Path
from fractions import Fraction as F
p=Path(__file__).resolve().parent
s=(p/'source.py').read_text().split('import mpmath as mp')[0]
s=s.replace('edge=ix((0,1,0,0));end=ix((0,2,0,0))',
'ep=[ix((0,1,0,0)),ix((0,2,0,0)),ix((0,1,1,0)),ix((0,2,1,0)),ix((3,4,3,3)),ix((3,5,3,3)),ix((3,4,4,3)),ix((3,5,4,3))]')
s=s.replace('E=np.zeros((N,4,3,24));E[[edge,end]]=np.eye(24).reshape(2,4,3,24)','E=np.zeros((N,4,3,96));E[ep]=np.eye(96).reshape(8,4,3,96)')
exec(compile(s,'<literal AP 102-RHS>','exec'))
E0=((0,1,0,0),1);E1=((0,1,1,0),1);E2=((3,4,3,3),1);E3=((3,4,4,3),1)
def hop(w,a):return tuple((v+(j==a))%6 for j,v in enumerate(w))
def trn(w):return tuple((v+3)%6 for v in w)
assert (trn(E0[0]),E0[1])==E2 and (trn(E1[0]),E1[1])==E3
edges=(E0,E1,E2,E3);fc={e:set() for e in edges}
for w,a,b in ((w,a,b) for w in product(range(6),repeat=4) for a in range(4) for b in range(a+1,4)):
  es={(w,a),(hop(w,a),b),(hop(w,b),a),(w,b)}
  for e in edges:
    if e in es:fc[e].add((w,a,b))
assert len(set(ep))==8 and all(len(v)==6 for v in fc.values())
assert len(fc[E0]&fc[E1])==len(fc[E2]&fc[E3])==1
assert not ((fc[E0]|fc[E1])&(fc[E2]|fc[E3]))
eta=[-1,-1,-1,1,1,1]
for t in range(6):
 assert (-1 if t==2 else 1)*eta[t]*eta[(t+1)%6]==(-1 if t==5 else 1)
print("literal AP translation gauge sign and disjoint connected Wilson A/B faces verified")
M=Z[ep].reshape(96,102)
for tag,mat in [('A K',M[:48,:48]),('B K',M[48:,48:96]),('AB K',M[48:,:48]),('F A',M[:48,96:]),('F B',M[48:,96:])]:
 print(tag,'s',np.linalg.norm(mat,2),'f',np.linalg.norm(mat,'fro'),flush=True)
def gp(rr,ii):
 rr=rr.astype(object);ii=ii.astype(object)
 G=rr.T@rr+ii.T@ii;H=rr.T@ii-ii.T@rr
 for _ in range(6):G,H=G@G-H@H,G@H+H@G
 assert all(z==0 for z in np.diag(H))
 return sum(map(int,np.diag(G)))
zz=tuple(v[ep].reshape(96,102) for v in x)
def exact_sub(R,C):
 return tuple(v[np.ix_(list(R),list(C))] for v in zz)
Aa=range(48);Bb=range(48,96);Cc=range(96,102)
gg=F(1295,2592);solver=F(1,10**10)/gg
for R,C,t in ((Aa,Aa,F(303,1000)),(Bb,Bb,F(303,1000)),(Bb,Aa,F(53,100000))):
 a,b=exact_sub(R,C)
 assert F(gp(a,b),dd**128)<(t-solver)**128
def fn(R,C):
 a,b=exact_sub(R,C)
 return F(sum(int(v)*int(v) for z in (a,b) for v in z.flat),dd*dd)
assert fn(Aa,Cc)<(F(229,1000)/F(141422,100000)-solver)**2
assert fn(Bb,Cc)<(F(165,10000)/F(141422,100000)-solver)**2
assert F(141422,100000)**2>2
assert fn(Bb,Aa)>(F(16,10000)+solver)**2
print('directed 4-link guards true: A/B .303, cross .00053 with Frobenius >.0016; F A .229/B .0165')

