exec(open('u10-recover/check_current_trace_cokernel_receiver851.py').read().split('for I0,T0')[0])
from functools import lru_cache
K=lru_cache(None)(K); MP=lru_cache(None)(MP)
rows=[]
for a,f,b,c,d,sig,eout in product(B,B,B,B,B,range(4),B):
 v1=v2=0
 for mu,e,rho in product(range(4),B,range(4)):
  w=Tplus[2*mu+e,f]
  if not w:continue
  v1+=w*K(e,b,c,d,mu,rho)*MP(rho,a,sig,eout)
  v2+=w*K(a,b,c,d,mu,rho)*MP(rho,e,sig,eout)
 rows.append(((a,f,b,c,d,sig,eout),[s.simplify(v1),s.simplify(v2)]))
M=s.Matrix([row for k,row in rows]); print('rank',M.rank(),'nullspace',M.nullspace())
print('example',next((k,v) for k,v in rows if any(v)))
# Contract output coefficients with complementary spin1/2 trace subspace tensor; check that result vanishes
# because scalar contact vector is a coefficient functional on actual JTL, not its trace part.
Q=s.Matrix(8,2,lambda i,o:sum(ti[i//2,2*b+o]*E[i%2,b] for b in B))
for col in range(2):
 for a,f,b,c,d in product(B,repeat=5):
  vec=s.Matrix([v[col] for k,v in rows if k[:5]==(a,f,b,c,d)])
  assert vec.T*Q==s.zeros(1,2)
print('PASS each lower trace-merger contribution is the literal gamma-traceless J direction.')
