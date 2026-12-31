import sympy as s
i=s.I
px=s.Matrix([[0,1],[1,0]])
py=s.Matrix([[0,-i],[i,0]])
pz=s.diag(1,-1)
sig=[px,py,pz,s.eye(2)]
eps=s.Matrix([[0,1],[-1,0]])
gam=[s.kronecker_product(py,q) for q in sig[:3]]+[s.kronecker_product(px,s.eye(2))]
Co=-s.diag(eps,-eps)
t=[(g*Co.inv())[:2,2:] for g in gam]
e=[1,1,1,-1];w=[-i,-i,-i,1]
def zero(a): return s.simplify(a)==0
for mu in range(4):
 for nu in range(4):
  assert zero(s.trace(sig[mu].T*eps*t[nu])+2*e[nu]*w[nu]*int(mu==nu)),(mu,nu)
print('PASS16: actual finite t contraction')
for mu in range(4):
 assert zero(w[mu]/s.conjugate(w[mu])+e[mu])
 assert (eps*t[mu] +e[mu]*w[mu]*sig[mu].T).applyfunc(s.simplify)==s.zeros(2)
print('PASS4+4 weight and mixed matrix identities')
for a in range(4):
 for b in range(4):
  for c in range(4):
   for d in range(4):
    L=s.LeviCivita(a,b,c,d)
    assert -e[a]*e[b]*L == e[c]*e[d]*L
print('PASS256 orientation products')
