"""Rational finite tests of the simultaneous-space and visibility arguments.

The rank-one normal matrices test the abstract reduction, without modelling
the Wilson kernel or the probability of any gauge configuration.
"""
from fractions import Fraction
from itertools import combinations, product
from sympy import Matrix, Rational as R, diag, eye, symbols, zeros


def projection(B):
    C = Matrix.hstack(*B.columnspace())
    return C*(C.T*C).inv()*C.T


def gram_det(A, Q):
    return (Q.T*A*Q).det()/(Q.T*Q).det()


def response():
    d = 6
    D0 = diag(*(R(i+3, 9) for i in range(d)))
    v = Matrix([1,2,-1,1,-2,1])
    s = symbols('s')
    examples = 0
    for b,t in product([1,2,3,4],[R(1,32),R(1,50)]):
        # Fix this exterior subspace before picking a perturbation.
        Q = Matrix.hstack(*[D0**(-j)*v for j in range(1,b+1)])
        P = projection(Q)
        V = Matrix.hstack(*Q.T.nullspace())
        assert P == P.T == P*P
        assert P*V == zeros(d,d-b)
        for lam in (0,t/2,t,2*t):
            w = (D0-lam*eye(d)).inv()*v
            D = D0-v*v.T/(w.dot(v))
            assert D*w == lam*w and (D-D0).rank()==1
            error = w.dot((eye(d)-P)*w)/w.dot(w)
            assert error <= (3*lam)**(2*b)
            approx = sum((lam**(j-1)*D0**(-j)*v for j in range(1,b+1)),zeros(d,1))
            assert w-approx == lam**b * D0**(-b)*w
            # Check the hard gap and clipped determinant bound directly
            # for the one-column choice, including a tilted exact kernel.
            A = D*D
            F = V.T*A*V
            lower = F-4*t*t*(1-error)*V.T*V
            assert all(lower[:i,:i].det()>0 for i in range(1,d-b+1))
            if b == 1:
                g = (Q.T*A*Q-Q.T*A*V*F.inv()*V.T*A*Q)[0]/Q.dot(Q)
                assert lam**2 <= g <= lam**2/(1-error)
                det_hard = gram_det(A,V)
                assert A.det() == det_hard*g
                poly = (A-s*eye(d)).det(method='berkowitz')
                clipped = (A.det()/lam**2 if lam else -poly.diff(s).subs(s,0))*max(t*t,lam**2)
                hat = det_hard*max(t*t,g)
                assert 1 <= clipped/hat <= 1/(1-error), (lam,t,clipped/hat,1/(1-error),g)
            # Discard a spatial set, projecting onto the remaining span.
            T = diag(1,1,0,0,0,0)
            cut = projection((eye(d)-T)*Q)
            assert w.dot((eye(d)-cut)*w)<=w.dot(T*w)+error*w.dot(w)
            examples += 1
    return examples


def matched():
    # Enumerate ordered-design averages via subsets. Every subset has the
    # same number of orderings. Occupancies can depend on both fields.
    d = 7
    q = 2
    out = 0
    for hits in product(range(q), repeat=d):
        indices = [i for i,v in enumerate(hits) if v]
        k = len(indices)
        scores = [Fraction(1+hits[i]+hits[(i+1)%d],3) for i in range(d)]
        for m in range(1,k+1):
            draws = list(combinations(indices,m))
            val = sum(sum(scores[i] for i in S) for S in draws)/len(draws)
            assert val == Fraction(m,k)*sum(scores[i] for i in indices)
            if 2*q*k>=d:
                assert val <= Fraction(2*m*q,d)*sum(scores)
            out += 1
    return out


if __name__ == "__main__":
    print("Exterior spaces, ranks, hard and clipped checks",response())
    print("Matched inclusion averages", matched())
