from itertools import product
import sympy as s
I=s.I
P=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
G=[s.Matrix(3,3,lambda a,b:s.simplify(s.trace(P[a]*(I*p*P[b]-P[b]*I*p))/2)) for p in P]
eps=lambda a,b,c:s.LeviCivita(a,b,c)
assert all(G[c][a,b]==-2*eps(a,c,b) for a,b,c in product(range(3),repeat=3))
# Independently derive invariant dimensions from infinitesimal global color action.
def invariants(n):
    ix=list(product(range(3),repeat=n))
    N=len(ix); pos={a:i for i,a in enumerate(ix)}
    M=s.zeros(3*N,N)
    for c in range(3):
      for row,a in enumerate(ix):
        for slot in range(n):
          for b in range(3):
            v=a[:slot]+(b,)+a[slot+1:]
            M[c*N+row,pos[v]]+=G[c][a[slot],b]
    return ix,M
for n,want in [(1,0),(2,1),(3,1),(4,3)]:
    ix,M=invariants(n)
    actual=len(ix)-M.rank()
    assert actual==want,(n,actual)
    print('rank',n,'invariant dimension',actual)
ix,M=invariants(3)
assert M*s.Matrix([eps(*a) for a in ix])==s.zeros(M.rows,1)
ix,M=invariants(4); d=lambda a,b:s.Integer(a==b)
B=s.Matrix([[d(a,b)*d(c,e),d(a,c)*d(b,e),d(a,e)*d(b,c)] for a,b,c,e in ix])
assert M*B==s.zeros(M.rows,3) and B.rank()==3
for b,e in product(range(3),repeat=2):
    assert sum((G[a]*G[e])[a,b] for a in range(3))==0
    assert sum((G[e]*G[a])[a,b] for a in range(3))==8*d(b,e)
    got=[sum(B[ix.index((a,b,a,e)),c] for a in range(3)) for c in range(3)]
    assert got==[d(b,e),3*d(b,e),d(b,e)]
print('all exact ordered raw Pauli generator contacts passed')
