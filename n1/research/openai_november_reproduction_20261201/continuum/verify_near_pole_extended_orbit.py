from fractions import Fraction as F
from itertools import product
import numpy as np

# A finite distribution with exact S² moments through degree four.
def mom(q):
    if any(n % 2 for n in q): return F(0)
    d = sum(q)
    axes = F(sum(all(not n or i == j for i,n in enumerate(q))
                 for j in range(3)), 3)
    return F(2,5)*axes + F(3,5)*F(1,3)**(d//2)
assert mom((0,0,0)) == 1
for i,j,k,l in product(range(3), repeat=4):
    q = tuple((i,j,k,l).count(s) for s in range(3))
    assert mom(q)==F((i==j)*(k==l)+(i==k)*(j==l)+(i==l)*(j==k),15)
for i,j in product(range(3), repeat=2):
    q = tuple((i,j).count(s) for s in range(3))
    assert mom(q)==F(i==j,3)

# Exact generic small Hermitian real orbit quadratic, including diagonal terms.
from collections import defaultdict
B = np.array([[((i+2)*(j+2)+3*(i+j+1))%17-8 for j in range(9)]
              for i in range(9)], dtype=int)
def ex(word):
    return np.prod([mom(tuple(word.count(3*x+s) for s in range(3)))
                    for x in range(3)])
terms = [(i,j,int(B[i,j])) for i in range(9) for j in range(9)]
mean = sum(b*ex((i,j)) for i,j,b in terms)/3
var = sum(b*c*ex((i,j,k,l)) for i,j,b in terms for k,l,c in terms)/9-mean**2
diag = sum(F(2,15)*(int(np.sum(A*A))-F(int(np.trace(A))**2,3))
           for A in (B[3*x:3*x+3,3*x:3*x+3] for x in range(3)))
off = sum(int(np.sum(A*A)) for A in
          (B[3*x:3*x+3,3*y:3*y+3] for x in range(3) for y in range(x+1,3)))
assert mean == F(int(np.trace(B)),9)
assert var == (diag + F(4,9)*off)/9

# N=3 native AP adjoint links, noncommuting order-4 rotations, both planes.
N = 3
xs = list(product(range(N),repeat=4))
I=np.eye(3,dtype=int)
r=np.array([[0,-1,0],[1,0,0],[0,0,1]], dtype=int)
s=np.array([[1,0,0],[0,0,-1],[0,1,0]], dtype=int)
assert not np.array_equal(r@s,s@r)
def y(x,a):
    z=list(x); z[a]=(z[a]+1)%N
    return tuple(z)
def t(x,a):
    return (-1 if a==0 and x[0]==N-1 else 1) * (
        np.linalg.matrix_power(r,(sum(x)+a)%4) @
        np.linalg.matrix_power(s,(sum((j+1)*x[j] for j in range(4))+2*a)%4))
def sq(a): return int(a@a)
vs={x:np.array([(sum((i+j+1)*x[j] for j in range(4))+i+1)%11-5
                for i in range(3)]) for x in xs}
counts=defaultdict(int)
lhs=rhs=0
for x in xs:
    for a,b in [(0,1),(2,3)]:
        xa,xb=y(x,a),y(x,b)
        u,w,z,p=t(x,a),t(xa,b),t(xb,a).T,t(x,b).T
        xab=y(xa,b)
        es=[vs[x]-u@vs[xa], vs[xa]-w@vs[xab], vs[xab]-z@vs[xb], vs[xb]-p@vs[x]]
        defect=vs[x]-u@w@z@p@vs[x]
        assert np.array_equal(defect, es[0]+u@es[1]+u@w@es[2]+u@w@z@es[3])
        assert sq(defect)<=4*sum(map(sq,es))
        lhs+=sq(defect)
        for edge in [(x,a),(xa,b),(xb,a),(x,b)]: counts[edge]+=1
        rhs+=4*sum(map(sq,es))
assert len(counts)==4*N**4 and set(counts.values())=={2}
assert rhs==8*sum(sq(vs[x]-t(x,a)@vs[y(x,a)]) for x in xs for a in range(4))
print(f'S² moments: 9 second, 81 fourth; exact mixed-block variance {var}.')
print(f'Original AP lattice: {2*N**4} plaquette defects, {4*N**4} edge multiplicities; {lhs} <= {rhs}.')

# Exact Wilson spin hopping at a seam, clearing the sole factor two.
# τ = σ_j include imaginary entries; Python complex doubles represent the
# integral arithmetic here exactly (all quantities are small Gaussian integers).
o=np.zeros((2,2),dtype=complex); i2=np.eye(2,dtype=complex)
sig=[np.array(x,dtype=complex) for x in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
gam=[np.block([[o,i2],[i2,o]])]+[np.block([[o,1j*h],[-1j*h,o]]) for h in sig]
i4=np.eye(4,dtype=complex)
for a,b in product(range(4), repeat=2):
    assert np.array_equal(gam[a]@gam[b]+gam[b]@gam[a],2*(a==b)*i4)
def z(x,a):
    h=list(x); h[a]=(h[a]-1)%N
    return tuple(h)
mden,mnum=2592,-1
for x in xs:
    hops={(x,):2*(4*mden+mnum)*np.eye(12,dtype=complex)}
    for a in range(4):
        assert (y(x,a),) not in hops and (z(x,a),) not in hops
        hops[(y(x,a),)]=-mden*np.kron(i4+gam[a], t(x,a).T)
        hops[(z(x,a),)]=-mden*np.kron(i4-gam[a], t(z(x,a),a))
    hh=sum(H.conj().T@H for H in hops.values())
    assert np.array_equal(hh, 4*((4*mden+mnum)**2+4*mden**2)*np.eye(12))
print(f'Complete AP Wilson H² diagonal at m={mnum}/{mden}: {len(xs)} sites with eight distinct spin-color hops each.')
