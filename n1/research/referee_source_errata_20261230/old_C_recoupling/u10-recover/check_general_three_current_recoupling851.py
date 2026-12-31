exec(open('u10-recover/check_trace_compatible_three_current_recoupling851.py').read().split('pe=dict')[0])
from functools import lru_cache
K=lru_cache(None)(K); MP=lru_cache(None)(MP); MM=lru_cache(None)(MM)
Kref={(r,n):P[r,n].subs(dict(zip(p,[0,0,0,1])))[:2,2:] for r,n in product(range(4),repeat=2)}
Kmat=s.BlockMatrix([[Kref[m,n] for n in range(3)] for m in range(3)]).as_explicit()
U0=s.Matrix.hstack(*Kmat.columnspace()).conjugate(); V0=s.Matrix.hstack(*Kmat.T.columnspace()).conjugate()
Ip=[U0[2*m:2*m+2,:] for m in range(3)]; Im=[V0[2*m:2*m+2,:] for m in range(3)]
d=lambda i,j:int(i==j)
basis=[
 ('A gamma pslash gamma',lambda r,n:G[r]*G[3]*G[n]),
 ('B p_r gamma_n',lambda r,n:d(r,3)*G[n]),
 ('C p_n gamma_r',lambda r,n:d(n,3)*G[r]),
 ('D delta_rn pslash',lambda r,n:d(r,n)*G[3]),
 ('E p_r p_n pslash',lambda r,n:d(r,3)*d(n,3)*G[3])]
mat=[]
basis_arrays=[]
for name,fn in basis:
 Kp={(r,n):(fn(r,n)*Ci)[:2,2:] for r,n in product(range(4),repeat=2)}
 basis_arrays.append(s.Matrix([Kp[r,n][a,f] for r,n,a,f in product(range(4),range(4),B,B)]))
 Km={(r,n):-Kp[n,r].T for r,n in product(range(4),repeat=2)}
 Gp={(rho,a,nu,f):s.simplify(sum(MP(rho,a,sig,e)*Kp[sig,nu][e,f] for sig,e in product(range(4),B))) for rho,a,nu,f in product(range(4),B,range(3),B)}
 Gm={(rho,f,mu,e):s.simplify(sum(MM(rho,f,sig,d)*Km[sig,mu][d,e] for sig,d in product(range(4),B))) for rho,f,mu,e in product(range(4),B,range(3),B)}
 ou=[]
 for c,d0,g,h in product(B,repeat=4):
  v=[0,0,0]
  for a,b,mu,nu,e,f,rho in product(B,B,range(3),range(3),B,B,range(4)):
   w=Ei[a,b]*Ip[mu][e,g]*Im[nu][f,h]
   if not w: continue
   v[0]+=-w*K(e,b,c,d0,mu,rho)*Gp[rho,a,nu,f]
   v[1]+=-w*K(a,b,c,d0,mu,rho)*Gp[rho,e,nu,f]
   v[2]+=+w*K(a,b,c,d0,nu,rho)*Gm[rho,f,mu,e]
  ou.append(((c,d0,g,h),[s.simplify(x) for x in v]))
 M=s.Matrix([v for k,v in ou])
 print(name,'rank',M.rank(),'row0011',M[3,:], 'nonzero',[(k,v) for k,v in ou if any(v)])
 mat.append(M)
assert mat[0]-mat[1]-mat[2]+mat[4] != s.zeros(16,3)
Mtrans=mat[0]-mat[1]-mat[2]+mat[4]
assert Mtrans[:,0]==s.zeros(16,1) and Mtrans[:,1]+Mtrans[:,2]==s.zeros(16,1)
assert s.Matrix.hstack(*basis_arrays).rank()==5
assert mat[0][:,0] == mat[1][:,0]
assert mat[0][:,1]+mat[0][:,2] == mat[1][:,1]+mat[1][:,2]
for X in mat[2:]:
 assert X[:,0]==s.zeros(16,1) and X[:,1]+X[:,2]==s.zeros(16,1)
print('PASS 5 independent little-group invariant basis arrays, first-slot divergence alone controls all lower W merger contributions.')
