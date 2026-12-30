"""Integer truncation, clipped mixtures, signed derivatives and spatial cumulants."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import prod
from sympy import (Matrix, eye, diag, symbols, expand, simplify,
                   diff, Poly, Rational as Q, I)


def cut(xs, k, t, y):
    if not k:
        return 0
    if not xs:
        return 1
    h = max(t, xs[0])
    return h*cut(xs[1:], k, t, y) - (h-max(y, xs[0]))*cut(xs[1:], k-1, t, y)


def integer_tests():
    n = 0
    for l in range(6):
        for xs in combinations_with_replacement((0,1,3,5,9), l):
            for y in (0,2,3,5):
                t = 5
                h = [max(t, a) for a in xs]
                r = [max(y, a) for a in xs]
                for k in range(l+2):
                    e = cut(xs,k,t,y)-prod(r)
                    assert k<=l or e==0
                    for R in (0,1,7,1000):
                        assert R**k*abs(e) <= prod(a+R*(a-b) for a,b in zip(h,r))
                        n += 1
    return n


def profile():
    # Squared thresholds T=12, Y=12(1-x).
    x,z = symbols("x z")
    laws = [
        [(7,[0,1,3,17]), (11,[5,6,15,19]), (13,[0,0,2,3]), (2,[13,15,16,21])],
        [(3,[1,3,6,20]), (7,[0,5,13,15]), (1,[0,0,0,0]), (5,[0,1,2,3])]]
    T = 12
    knots = sorted({Q(0),Q(1)}|{1-Q(u,T) for law in laws for _,xs in law for u in xs if u<T})
    checks=0
    for l,r in zip(knots,knots[1:]):
        s=(l+r)/2
        F_val=[]
        means=[]
        for law in laws:
            top = sum(w*prod(max(T,u) for u in xs) for w,xs in law)
            poly=0
            raw=0
            excess=0
            mean=0
            mom2=0
            square=0
            for w,xs in law:
                mask=[min(1-Q(u,T),1) if u<=T else Q(0) for u in xs]
                d=[x if s<c else c for c in mask]
                hard = w*prod(max(T,u) for u in xs)
                prob=Q(hard,top)
                poly+=prob*prod(1-z*a for a in d)
                shifted=w*prod(T*(1-x) if u<=T*(1-s) else u for u in xs)
                raw+=shifted
                excess+=2*sum(1 for u in xs if u<=T*(1-s))*shifted
                mean+=prob*sum(d)
                mom2+=prob*sum(d)**2
                square+=prob*sum(a*a for a in d)
            assert expand(poly.subs(z,1)*top-raw)==0
            assert expand(-2*(1-x)*diff(raw,x)-excess)==0
            f=Poly(expand(poly),z)
            g=[0]
            for j in range(1,7):
                g.append(expand(f.nth(j)-sum(i*g[i]*f.nth(j-i) for i in range(1,j))/j))
            assert expand(g[1]+mean)==0
            assert expand(2*g[2]-mom2+mean**2+square)==0
            # Formal inverse check on a rational interior threshold.
            at_s=poly.subs(x,s)
            ln_derivative=sum(i*p.subs(x,s)*z**(i-1) for i,p in enumerate(g) if i)
            e=Poly(expand(at_s*ln_derivative-diff(at_s,z)),z)
            assert all(e.nth(j)==0 for j in range(6))
            F_val.append(raw)
            means.append(excess)
            checks+=1
        I0,A0=F_val
        u,v=means
        assert expand(2*(1-x)*(diff(A0,x)*I0-diff(I0,x)*A0)-(u*A0-v*I0))==0
    return checks


def subsets(n):
    return [S for j in range(n+1) for S in combinations(range(n),j)]


def spatial():
    z=symbols('z')
    # Self-dual matrices with paired complex eigenvalues and noncommuting phases.
    # Entries are quaternion blocks with two complex columns.
    J=Matrix([[0,1],[-1,0]])
    K=diag(I,-I)
    R=eye(2)
    U=(Matrix.vstack(Matrix.hstack(3*R,4*J),Matrix.hstack(4*J,3*R))/5)
    W=(Matrix.vstack(Matrix.hstack(5*R,12*K),Matrix.hstack(12*K,5*R))/13)
    H=diag(U,R)*diag(R,W)
    assert H.H*H==eye(6) and J*K!=K*J
    terms=[]
    for q,p in [([0,1,3],Q(2,7)),([2,3,5],Q(5,7))]:
        B=H*diag(*(v for u in q for v in (u,u)))*H.H/1000
        M={}
        for S in subsets(3):
            ii = [2*i+j for i in S for j in (0,1)]
            # Principal quaternion minor is the nonnegative square root.
            c=expand(B.extract(ii,ii).det(method="domain-ge"))
            M[S]=simplify(c**Q(1,2))
            assert M[S].is_Rational and M[S]>=0
        poly=sum((-z)**len(S)*v for S,v in M.items())
        assert expand(poly-prod(1-z*Q(v,1000) for v in q))==0
        terms.append((p,M))
    avg={S:sum(p*m[S] for p,m in terms) for S in subsets(3)}
    def parts(S):
        if not S:
            yield []
            return
        for u in parts(S[1:]):
            yield [(S[0],)]+u
            for i,B in enumerate(u):
                yield u[:i]+[(S[0],)+B]+u[i+1:]
    u={}
    for S in subsets(3)[1:]:
        u[S]=avg[S]-sum(prod(u[B] for B in a) for a in parts(S) if len(a)>1)
    assert any(a<0 for a in u.values())
    def partition(W):
        return expand(sum((-z)**len(S)*prod(u[B] for B in a)
                          for S in subsets(3) if set(S)<=W for a in parts(S)))
    labels=set(range(3))
    for i in labels:
        assert sum(8**len(S)*abs(v) for S,v in u.items() if i in S)<Q(1,4)
        assert expand(partition(labels)-partition(labels-{i})
                      -sum((-z)**len(S)*v*partition(labels-set(S))
                           for S,v in u.items() if i in S))==0
    assert expand(partition(labels)-sum((-z)**len(s)*p for s,p in avg.items()))==0
    return len(u)


def sensitivity():
    # Same first count bound at all cutoffs, different void factors.
    # A single near-certain activation drives the root down to one.
    for m in (4,8,16,32,64):
        d=1-F(1,m*m)
        assert 1 < 1/d <= 1+F(2,m*m)
        assert 1-d==F(1,m*m)
        # Two distinct independent low-density arrays need only a bounded
        # total change under (S4), despite diverging means.
        p=F(1,8*m)
        q=p+F(1,8*m*m)
        assert 2*q<=F(1,4) and m*m*2*(q-p)==F(1,4)
        assert m*m*p==F(m,8)
    return 5


if __name__=="__main__":
    print('C2-C8 integer truncations',integer_tests(),'exact sweep pieces',profile())
    print('S1-S4 spatial cumulants',spatial(),'sensitivity cases',sensitivity())
