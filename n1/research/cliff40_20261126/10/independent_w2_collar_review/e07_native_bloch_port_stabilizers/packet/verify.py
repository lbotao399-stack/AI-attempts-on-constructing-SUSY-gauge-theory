import runpy, sys
from pathlib import Path
from hashlib import sha256
q,*args=sys.argv[1:]
assert sha256(Path(q).read_bytes()).hexdigest()=='dc1c7f8e493c61b181c89aeef5b79e7943cd67011aca7fb1db54dddc3927964b'
sys.argv=[q,*args]
d=runpy.run_path(q)
I,G,G5,J,mul,adj,conj,scl=[d[k] for k in ('I','G','G5','J','mul','adj','conj','scl')]
Sj=scl(mul(G5,G[2]),1j); Sb=scl(mul(G5,G[3]),1j)
C=mul(mul(Sb,J),conj(Sj))
def conj_sim(U,M): return mul(mul(U,M),adj(U))
assert conj_sim(C,conj(G[2]))==scl(G[2],-1)
assert conj_sim(Sb,G[2])==G[2]
def P(e): return tuple(tuple(I[i][j]+e*G[2][i][j] for j in range(4)) for i in range(4))
def mv(A,v): return tuple(sum(a*j for a,j in zip(row,v)) for row in A)
def vec_col(A,j): return tuple(row[j] for row in A)
for e in (-1,1):
 p=P(e); u,v=vec_col(p,0),vec_col(p,1)
 assert any(u) and any(v)
 assert mv(Sb,u)==tuple(-x for x in u)
 assert mv(Sb,v)==v
 seed=tuple(x+y for x,y in zip(u,v))
 image=mv(Sb,seed)
 assert tuple((x-y)/2 for x,y in zip(seed,image))==u
 assert tuple((x+y)/2 for x,y in zip(seed,image))==v
 assert conj_sim(C,conj(p))==P(-e)
 assert conj_sim(G5,p)==P(-e)
# For each sector representative k_a=0 or 1, k_b=0,...,6, k_j=0,...,11.
rows={(a,b,t):(2 if a==0 else 4)//(2 if b in (0,6) else 1) for a in (0,1) for b in range(7) for t in range(12)}
assert len(rows)==168 and sum(rows.values())==432
assert {r:list(rows.values()).count(r) for r in set(rows.values())}=={1:24,2:84,4:60}
print('PASS exact opposite reflection parities, mixed-spin regeneration, antiunitary endpoint port swap, gamma5 port complement')
print('PASS solve schedule 24x1 + 84x2 + 60x4 = 432 RHS across 168 representatives. No inverses run.')

