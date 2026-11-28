# Same exact interval substrate; fixed full G0 restrictions are precontracted.
from e07_kl_wide_x_macro_q8_lib import *
code=__import__('inspect').getsource(cache)
prefix=code[:code.index(' def atom(')].replace('def cache(U):','def precontract(U):')
suffix="""
 endpoints=(Q[0],nbr(*Q))
 Qports=[(a,s,c)for a in endpoints for s in range(4)for c in range(3)]
 @lru_cache(None)
 def lg(a,s,c,k):
  src,_,L,_=h0[k]
  return sum(GF[a,src][s][i]*v for i,j,v in L if c==j)
 @lru_cache(None)
 def fixed_col(b,t,d):
  raw=[sum(GF[dst,b][i][t]*v for i,j,v in R if j==d)for _,dst,_,R in h0]
  return [sum(k*v for k,v in zip(Krow,raw))for Krow in Kinv]
 @lru_cache(None)
 def gg(a,s,c,b,t,d):
  ret=int(c==d)*GF[a,b][s][t]
  return ret-sum(lg(a,s,c,k)*v for k,v in enumerate(fixed_col(b,t,d)))
 @lru_cache(None)
 def leafout(b,t,d,j):
  return source_contract(U,lambda a,s,c,k: gg(a,s,c,b,t,d) if k==j else 0)
 # Ensure all data used are fixed before per-Q evaluation.
 for b,t,d in Qports:
  for a,s,c in Qports:gg(a,s,c,b,t,d)
  for j in range(4):leafout(b,t,d,j)
 def atom(Qv):
  hq=halves_of({Q:Qv},(Q,)); assert len(hq)==8
  S=[]
  rhsq=[]
  for i,(_,dst,_,R) in enumerate(hq):
   S.append([int(i==j)+sum(v*u*gg(dst,s,c,src,t,d)for s,c,v in R for t,d,u in L)for j,(src,_,L,_) in enumerate(hq)])
   rhsq.append([sum(v*base_contr(dst,s,c,j)for s,c,v in R)for j in range(4)])
  X,pf=lu(S,rhsq);pf*=Pf0
  # source_contract returns the real part after checking reality of each
  # full operator application. An individual leaf or selected column need
  # not be real; this test belongs after the entire sum, using complex.
  z=gbase-sum(sum(u*leafout(src,t,d,j)for t,d,u in L)*X[i][j]for i,(src,_,L,_) in enumerate(hq)for j in range(4))
  assert z.imag.a<=0<=z.imag.b
  return pf*z.real,pf
 return atom
"""
# retain the full complex source contraction for independent coefficients.
exec('def full_source_contract(U,gs):\n'+source[c0:c1]+' return g\n')
exec(prefix+suffix.replace('return source_contract(U,lambda','return full_source_contract(U,lambda'))
