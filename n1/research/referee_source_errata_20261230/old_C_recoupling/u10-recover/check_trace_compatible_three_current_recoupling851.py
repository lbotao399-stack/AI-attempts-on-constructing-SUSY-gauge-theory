exec(open('u10-recover/check_mixed_current_cubic851.py').read().split("for n in range(4)")[0])
from itertools import product
B=range(2)
E=Ci[:2,:2]; Ed=Ci[2:,2:]; Ei=E.inv(); Edi=Ed.inv()
t=[(G[mu]*Ci)[:2,2:] for mu in range(4)]
# inverse map from vector bispinor using direct inverse
tm=s.Matrix(4,4,lambda idx,mu:t[mu][idx//2,idx%2]); ti=tm.inv()
def U(c,d,mu,rho):
 # d_{c}^{dot d}R_{d dot d}, symmetrized in c,d
 return s.expand(sum((t[mu][c,db]*Edi[db,dd]*t[rho][d,dd]+t[mu][d,db]*Edi[db,dd]*t[rho][c,dd])/2 for db,dd in product(B,repeat=2)))
def K(a,b,c,d,mu,rho):
 return E[a,b]*U(c,d,mu,rho)+E[a,c]*U(b,d,mu,rho)+E[a,d]*U(b,c,mu,rho)
# qR maps on physical vector-current: plus 1/3 J+2/3 swap; minus negative swapped analogue.
def MP(rho,a,sig,e):
 return s.Rational(1,3)*int(rho==sig)*int(a==e)+s.Rational(2,3)*sum(ti[rho,2*b+db]*t[sig][a,db]*int(b==e) for b,db in product(B,repeat=2))
def MM(rho,a,sig,e):
 return -s.Rational(1,3)*int(rho==sig)*int(a==e)-s.Rational(2,3)*sum(ti[rho,2*b+db]*t[sig][b,a]*int(db==e) for b,db in product(B,repeat=2))
pe=dict(zip(p,[0,0,0,1])); Kp={(r,n):P[r,n].subs(pe)[:2,2:] for r,n in product(range(4),repeat=2)}
Km={(r,n):-P[r,n].subs(pe)[2:,:2] for r,n in product(range(4),repeat=2)}
Gp={(rho,a,nu,f):s.simplify(sum(MP(rho,a,sig,e)*Kp[sig,nu][e,f] for sig,e in product(range(4),B))) for rho,a,nu,f in product(range(4),B,range(3),B)}
Gm={(rho,f,mu,e):s.simplify(sum(MM(rho,f,sig,d)*Km[sig,mu][d,e] for sig,d in product(range(4),B))) for rho,f,mu,e in product(range(4),B,range(3),B)}
# spectator spin1/2 inclusions: use gamma commutator maps adjoint.
Kmat=s.BlockMatrix([[Kp[m,n] for n in range(3)] for m in range(3)]).as_explicit()
U0=s.Matrix.hstack(*Kmat.columnspace()).conjugate()
V0=s.Matrix.hstack(*Kmat.T.columnspace()).conjugate()
Ip=[U0[2*m:2*m+2,:] for m in range(3)]
Im=[V0[2*m:2*m+2,:] for m in range(3)]
# After active q0 W trace, scalar array on W symmetric spin1, spectator spinors spin1/2 each.
ou=[]
for c,d,g,h in product(B,repeat=4):
 # first q0(B1), second q1(B0)/2 + derivative term, third q2(B0)/2 + derivative term
 v=[0,0,0]
 for a,b,mu,nu,e,f,rho in product(B,B,range(3),range(3),B,B,range(4)):
  w=Ei[a,b]*Ip[mu][e,g]*Im[nu][f,h]
  if not w: continue
  v[0]+= -w*K(e,b,c,d,mu,rho)*Gp[rho,a,nu,f]
  v[1]+= -w*K(a,b,c,d,mu,rho)*Gp[rho,e,nu,f]
  v[2]+= +w*K(a,b,c,d,nu,rho)*Gm[rho,f,mu,e]
 v=[s.simplify(x) for x in v]
 ou.append(((c,d,g,h),v))
print('raw projected arrays',[(k,v) for k,v in ou if any(v)])
M=s.Matrix([v for k,v in ou])
print('rank',M.rank(), 'null space',M.nullspace())
assert M.rank()==1 and M[:,0]==s.zeros(M.rows,1) and M[:,1]+M[:,2]==s.zeros(M.rows,1)
print("PASS zero q0(B1) column and exact cancellation of equal half-B+derivative columns in the trace-compatible doubly transverse spin1/2 projection.")
