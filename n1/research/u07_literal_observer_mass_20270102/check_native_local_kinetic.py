"""Exact finite diagnostic of literal native color/Wilson definitions.
No physical history/analytic moment or formal spectral proof is claimed.
"""
from itertools import product, combinations
import sympy as sp

I=sp.I
Q=sp.Rational
E=(sp.Matrix([[0,I],[I,0]]),sp.Matrix([[0,1],[-1,0]]),sp.Matrix([[I,0],[0,-I]]))
g=(sp.Matrix([[0,0,0,-I],[0,0,-I,0],[0,I,0,0],[I,0,0,0]]),
   sp.Matrix([[0,0,0,-1],[0,0,1,0],[0,1,0,0],[-1,0,0,0]]),
   sp.Matrix([[0,0,-I,0],[0,0,0,I],[I,0,0,0],[0,-I,0,0]]),
   sp.Matrix([[0,0,1,0],[0,0,0,1],[1,0,0,0],[0,1,0,0]]))
def adj(u):
    return sp.Matrix(3,3,lambda a,b: sp.expand_complex(-sp.trace(E[a]*u*E[b]*u.conjugate().T)/2).expand())
a,b,c,d=sp.symbols("a b c d",real=True)
v=sp.Matrix([b,c,d])
u=a*sp.eye(2)+sum((v[i]*E[i] for i in range(3)),sp.zeros(2))
rr=adj(u)
assert (rr+rr.T-2*(a*a-b*b-c*c-d*d)*sp.eye(3)-4*v*v.T).applyfunc(sp.expand)==sp.zeros(3)
assert all(sp.trace(E[i].conjugate().T*E[j])==2*(i==j) for i in range(3) for j in range(3))
print("PASS exact native color basis and adjoint symmetric-part identity with symbolic real coefficients.")

n=2
sites=list(product(range(n),repeat=4))
slots=list(product(sites,range(4),range(3)))
idx={x:i for i,x in enumerate(slots)}
N=len(slots)
one=sp.eye(N,cls=sp.MutableSparseMatrix)
zero=sp.zeros(N,cls=sp.MutableSparseMatrix)
def adv(x,i):
    return tuple((v+(j==i))%n for j,v in enumerate(x))
def make_u(x,i):
    # Small rational unit quaternions, distinct noncommuting axes.
    t=Q(1+sum((j+1)*v for j,v in enumerate(x))+i,100000)
    return ((1-t*t)*sp.eye(2)+2*t*E[(sum(x)+i)%3])/(1+t*t)
U={(x,i):make_u(x,i) for x in sites for i in range(4)}
R={k:adj(u) for k,u in U.items()}
for k,u in U.items():
    assert (u*u.conjugate().T).applyfunc(sp.expand)==sp.eye(2) and sp.expand(u.det())==1
    assert R[k]*R[k].T==sp.eye(3)
T=[]
G=[]
for i in range(4):
    t={}
    h={}
    for x,s,a in slots:
        sign=-1 if x[i]==n-1 else 1
        y=adv(x,i)
        for b in range(3):
            if R[x,i][a,b]: t[idx[x,s,a],idx[y,s,b]]=sign*R[x,i][a,b]
        for t_spin in range(4):
            if g[i][s,t_spin]: h[idx[x,s,a],idx[x,t_spin,a]]=g[i][s,t_spin]
    T.append(sp.MutableSparseMatrix(N,N,t))
    G.append(sp.MutableSparseMatrix(N,N,h))
    assert T[-1].conjugate().T*T[-1]==one
    assert T[-1]*T[-1].conjugate().T==one
    assert G[-1].conjugate().T==G[-1] and G[-1]*G[-1]==one
for i,j in product(range(4),repeat=2):
    assert T[i]*G[j]==G[j]*T[i]
    if i!=j: assert G[i]*G[j]==-G[j]*G[i]
lap=[one-(t+t.conjugate().T)/2 for t in T]
diff=[(t-t.conjugate().T)/2 for t in T]
inc=[lap[i]+G[i]*diff[i] for i in range(4)]
star=lambda x:x.conjugate().T
comm=lambda a,b:a*b-b*a
pairs=zero.copy()
for i in range(4):
    assert lap[i]==star(one-T[i])*(one-T[i])/2
    assert star(inc[i])*inc[i]==star(inc[i])+inc[i]
for i,j in combinations(range(4),2):
    A=one-T[i]
    X=star(A)*comm(A,lap[j])/2
    cross=star(inc[i])*inc[j]+star(inc[j])*inc[i]
    gram=star(A)*lap[j]*A
    err=X+star(X)+G[j]*comm(lap[i],diff[j])+G[i]*comm(lap[j],diff[i])-G[i]*G[j]*comm(diff[i],diff[j])
    assert cross-gram==err
    pairs+=cross
    # Exact physical positive plaquette commutator block and collar.
    for x in sites:
        ab=U[x,i]*U[adv(x,i),j]
        ba=U[x,j]*U[adv(x,j),i]
        p=(ab*star(ba)).applyfunc(sp.expand)
        assert sp.expand(p.det())==1
        assert sp.expand(2-sp.trace(p)) < Q(1,120**2)
        assert adj(ab)-adj(ba)==(adj(p)-sp.eye(3))*adj(ba)
h0=-one+sum(inc,zero.copy())
chi=sp.MutableSparseMatrix(N,N,{(k,k):1 if s<2 else -1 for k,(x,s,a) in enumerate(slots)})
assert star(h0)==chi*h0*chi
assert star(h0)*h0==one+pairs
print(f"PASS literal native n={n}, {N} ordered slots, 4 AP unitary shifts, six exact cross decompositions and 96 positive plaquette block identities.")
