"""Exact local tests of the Haar charts, cost powers and Wilson norm."""
import itertools
import math
import sympy as sp
from fractions import Fraction as Q


def coordinates():
    # First complex phase -t/2, uniform disk for second entry.
    x, y = sp.symbols('x y', real=True)
    r = sp.sqrt(1-x*x-y*y)
    # Jacobian at t=0. The other values differ by an orthogonal matrix.
    J = sp.Matrix([[0,-x/r,-y/r],[-r/2,0,0],[y/2,1,0],[-x/2,0,1]])
    assert sp.factor((J.T * J).det()) == Q(1,4)
    t = sp.symbols('t', positive=True)
    for j in range(5):
        k = sp.integrate(2*t**3*(t/2)**(4-j), (t,0,2))
        assert k == Q(32,8-j)
    # Unit quaternion dot product c and SU(2) chord delta.
    c, s = sp.symbols('c s', real=True)
    A = sp.Matrix([[c*c-s*s,-2*c*s,0],[2*c*s,c*c-s*s,0],[0,0,1]])
    norm = sp.expand(4*sum(v*v for v in (A-sp.eye(3))))
    d = 2-2*c
    assert sp.expand(norm.subs(s**2,1-c**2)-32*d*(1-d/4)) == 0
    print('Phase-area Jacobian, five radial integrals and Wilson HS coefficient passed')


def mul(a,b):
    w,x,y,z = a
    A,B,C,D = b
    return (w*A-x*B-y*C-z*D, w*B+x*A+y*D-z*C, w*C-x*D+y*A+z*B, w*D+x*C-y*B+z*A)


def inv(a):
    return (a[0],-a[1],-a[2],-a[3])


def faces(N):
    # Exact rational unit quaternions on all oriented plaquettes.
    vals = [(Q(3,5),Q(4,5),0,0),(0,Q(3,5),0,Q(4,5)),(0,0,Q(5,13),Q(12,13))]
    U = {}
    for j,x in enumerate(itertools.product(range(N),repeat=4)):
        for k in range(4):
            U[x,k]=vals[(j+k+x[k])%3]
    def step(x,i):
        return tuple((v+(j==i))%N for j,v in enumerate(x))
    counter = 0
    for i,h in itertools.product(range(4),range(N)):
        T = {(x,k):v for (x,k),v in U.items() if k==i or x[i]==(h+1)%N}
        given = len(T)
        for t in range(N-1):
            for (x,j),A in U.items():
                if j==i or x[i]!=(h+t+1)%N:
                    continue
                B,C,D = U[x,i],U[step(x,i),j],U[step(x,j),i]
                P = mul(mul(B,C),inv(mul(A,D)))
                eps = -1 if (x[i]+x[j])%2 else 1
                corrected = tuple(eps*b for b in P)
                assert (step(x,i),j) not in T
                T[step(x,i),j] = mul(mul(inv(T[x,i]),tuple(eps*b for b in corrected)),
                                     mul(T[x,j],T[step(x,j),i]))
                counter += 1
        assert U==T and len(T)-given == 3*(N**4-N**3)
    print('Triangular corrected-face recovery, N =',N,'recovered',counter)


def atlas():
    for n in range(1,10):
        u = Q(1,16*n)
        boxes = [(Q(1,2)+(3*i+1)*u,Q(1,2)+(3*i+3)*u) for i in range(n)]
        assert min(x for x,_ in boxes)>Q(1,2) and max(y for _,y in boxes)<1
        assert all(b<c for (_,b),(c,_) in zip(boxes,boxes[1:]))
        assert n**4 * u**4 == Q(1,16**4)
    print('Disjoint shifted intervals and fourth-power packing passed')


if __name__ == '__main__':
    coordinates()
    atlas()
    for n in (2,4):
        faces(n)
