"""Exact operator checks. Finite identities only, no estimates by sampling."""
from itertools import product
import sympy as s


i = s.I
I2, I3, I4 = (s.eye(d) for d in (2, 3, 4))
x, y, z = s.Matrix([[0,1],[1,0]]), s.Matrix([[0,-i],[i,0]]), s.diag(1,-1)
tensor = s.kronecker_product
gamma = [tensor(x,I2), tensor(y,I2), tensor(z,x), tensor(z,y)]
chir = tensor(z,z)
axes = range(4)


def zero(a):
    assert all(s.expand(t) == 0 for t in a)


def bracket(a, b):
    return a*b-b*a


def response():
    # Equal side four. All wraps carry i sigma_3. Four AP switches cancel
    # their Ad action on the E12 color line. This check has index zero.
    # Fourier block from q into zero. Omit the common 1/volume from a link.
    # Positive tangent i sigma_3/2 acts as i on this line.
    U = s.diag(i,-i)
    E12 = s.Matrix([[0,1],[0,0]])
    assert U*E12*U.H == -E12 and bracket(U/2,E12) == i*E12
    h0 = -chir
    count = 0
    for q in [(0,0,0,0),(0,1,1,0),(1,0,0,0),(2,2,0,0),(1,1,3,1)]:
        phases = [i**k for k in q]
        L = [1-s.re(t) for t in phases]
        B = (sum(L)-1)*I4+sum((i*s.im(phases[j])*gamma[j] for j in axes),s.zeros(4))
        H = chir*B
        r = s.sqrt((sum(L)-1)**2+sum(s.im(t)**2 for t in phases))
        zero(H.H-H)
        zero(H*H-r**2*I4)
        Q = H/r
        D = (I4+chir*Q)/2
        for mu in axes:
            out = i*chir*((gamma[mu]-I4)*phases[mu]+gamma[mu]+I4)/2
            inc = i*chir*(gamma[mu]-I4+(I4+gamma[mu])*phases[mu].conjugate())/2
            for chi in (1,-1):
                P = (I4+chi*chir)/2
                V = I4-P
                J = V+chi*chir*D*V
                zero(J-(I4+chi*Q)*V/2)
                for A in (out,inc):
                    factor = (r-1)/(r**2-1) if r != 1 else s.Rational(1,2)
                    dQ = (A-h0*A*Q)*factor
                    # Linearized Q^2=1 and [H,Q]=0 determine the divided difference.
                    zero(h0*dQ+dQ*Q)
                    zero(h0*dQ-dQ*H+A*Q-h0*A)
                    zero(P*chir*dQ*V/2 - chi*P*A*J*factor)
                    count += 1
                zero(chi*P*(out+inc)*V/4-i*(2-L[mu])*P*gamma[mu]*V/4)
    return count


def color():
    # Rows are color components. Columns are complex coordinates on one Weyl line.
    A = [s.Matrix([[0,0,0],[0,0,-1],[0,1,0]]),
         s.Matrix([[0,0,1],[0,0,0],[-1,0,0]]),
         s.Matrix([[0,-1,0],[1,0,0],[0,0,0]])]
    def pair(u):
        return [u, u.conjugate()*i*y]
    us = pair(s.Matrix([[1,i],[1+i,1],[2,-i]]))
    vs = pair(s.Matrix([[2,1-i],[2*i,-1],[0,1+i]]))
    single = [pair(s.Matrix([[1,i] if j==a else [0,0] for j in range(3)]))
              for a in range(2)]
    def gram(vs):
        m = sum((v*v.H for v in vs),s.zeros(3)).applyfunc(s.expand)
        assert m == m.T
        return m
    def flatten(u):
        return s.Matrix(list(u))
    count = 0
    for chi in (1,-1):
        p = [j for j in axes if chir[j,j] == chi]
        m = [j for j in axes if chir[j,j] == -chi]
        g = [G[p,m] for G in gamma]
        for j,k in product(axes,repeat=2):
            assert s.trace(g[j].H*g[k]) == 2*int(j==k)
        for left,right in [(us,vs),(us+vs,us), (single[0],single[0]),
                           (single[0],single[1])]:
            P,Q = gram(left),gram(right)
            expected = (s.trace(P)*s.trace(Q)-s.trace(P*Q))/2
            actual = 0
            for G,B in product(g,A):
                mat = tensor(B,G)
                for u,v in product(left,right):
                    d = (flatten(u).H*mat*flatten(v))[0]/2
                    actual += d*d.conjugate()
            assert s.expand(actual-expected) == 0
            assert (expected == 0) == (left is right)
            count += 1
    return count


def kinetic():
    # Algebra of the Wilson commutators on noncommuting real rotations.
    rot = s.Matrix([[s.Rational(3,5), -s.Rational(4,5),0],
                    [s.Rational(4,5),s.Rational(3,5),0],[0,0,1]])
    T = [rot[a,a] for a in ([0,1,2],[2,0,1],[1,2,0])] + [rot.T]
    d = [I3-t for t in T]
    L = [I3-(t+t.T)/2 for t in T]
    b = [(t-t.T)/2 for t in T]
    h = -s.eye(12)+sum((tensor(I4,L[j])+tensor(gamma[j],b[j])
                         for j in axes),s.zeros(12))
    k, e = s.zeros(3),s.zeros(12)
    for j,r in product(axes,repeat=2):
        u = d[j].T*d[j]*d[r].T*d[r]
        q = d[j]*d[r]
        assert u == (q.T*q+bracket(d[r],d[j]).T*q
                     +(bracket(d[r],d[j].T)*d[j]).T*d[r])
        if j >= r:
            continue
        k += d[j].T*L[r]*d[j]
        a = d[j].T*bracket(d[j],L[r])
        e += tensor(I4,(a+a.T)/2)+tensor(gamma[r],bracket(L[j],b[r]))
        e += tensor(gamma[j],bracket(L[r],b[j]))
        e -= tensor(gamma[j]*gamma[r],bracket(b[j],b[r]))
    assert e != s.zeros(12)
    zero(h.H*h-s.eye(12)-tensor(I4,k)-e)
    zero(h*h.H-s.eye(12)-tensor(I4,k)-tensor(chir,I3)*e*tensor(chir,I3))
    return len(T)**2


if __name__ == "__main__":
    print("C1-C2 four AP divided differences", response())
    print("C3 paired Weyl color tests", color())
    print("C8-C9 Wilson mixed differences", kinetic())
