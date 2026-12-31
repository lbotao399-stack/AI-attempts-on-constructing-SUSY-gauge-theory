import sympy as s
from itertools import product, combinations, permutations
I=s.I
G=[s.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
s.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
s.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
s.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]])]
C=-G[3]*G[1]; Ci=C.inv(); H=s.diag(-2,-2,-2,6)
P=list(combinations(range(4),2)); B=range(2); M={(mu,nu):G[mu]*G[nu]*Ci for mu,nu in P}
def d(a,b): return int(a==b)
def K(mu,nu,rho,sigma):
 return -d(nu,sigma)*H[mu,rho]+d(nu,rho)*H[mu,sigma]+d(mu,sigma)*H[nu,rho]-d(mu,rho)*H[nu,sigma]
for a,b,c,e in product(B,repeat=4):
 v=sum(M[p][a,b]*M[q][c,e]*K(*p,*q) for p,q in product(P,repeat=2))
 assert s.simplify(v)==0,(a,b,c,e,v)
print('PASS same-chirality curvature covariance all16 entries at e4 in actual gamma/C convention; Wick W+ and J+ scalar colour factors cannot change zero.')
# At fixed nonzero separation the little group identifies all three J spinor labels
# with Weyl doublets. Pair Sym^3(S) with Sym^3(S) by the invariant epsilon.
ep=s.Matrix([[0,-1],[1,0]]); ei=ep.inv()
def P3(a,b):
 return sum(s.prod(ep[a[i],p[i]] for i in range(3)) for p in permutations(b))/6
out={}
for c,d,e,f in product(B,repeat=4):
 out[c,d,e,f]=s.simplify(sum(ei[a,b]*P3((b,c,d),(a,e,f)) for a,b in product(B,repeat=2)))
assert any(out.values())
print('PASS nonzero contraction of actual low-spin projector with unique diagonal-SU2 spin3/2 pairing; e.g.', next((k,v) for k,v in out.items() if v!=0))
