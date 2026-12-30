"""Exact arithmetic for the signed floor diagnostic and local rank insertion.
All model spectra here are finite diagnostics only.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
import sympy as s


def odds():
    # Several non-product laws. The third entry in each list includes two
    # excess zero slots. At zero these fields make no leading contribution.
    checks = 0
    for h in (0, 1):
        r = h+2
        for a, b in product(range(1, 5), repeat=2):
            def fixtures(k):
                def slots(x, y):
                    return [F(0)]*k+[x, x, y, y]+[F(1)]*(8-k-4)
                return [(a+k, slots(F(1, 8), F(1, 2))),
                        (2*b, slots(F(1, 4), F(3, 4))),
                        (a*b+k, slots(F(0), F(1, 2)))]
            I, A = fixtures(h), fixtures(r)
            def raw(T, k, t):
                return sum(w*prod(max(x,t) for x in sig[k:]) for w, sig in T)
            def exp_integral(T, k, t):
                # Exponential of the integrated conditional excess n-k.
                # On each interval the polynomial derivative has exact
                # numerator sum (n-k) C(y)/y^k. Check by coefficients.
                knots = sorted({F(0),t}|{v for _,sig in T for v in sig if v < t})
                ans = F(1)
                for lo,hi in zip(knots,knots[1:]):
                    mid = (lo+hi)/2
                    num = F(0)
                    terms = {}
                    for w,sig in T:
                        n = sum(x<=mid for x in sig)
                        c = w*prod(x for x in sig if x>mid)
                        terms[n-k] = terms.get(n-k,F(0))+c
                        num += (n-k)*w*prod(max(mid,x) for x in sig[k:])
                    assert num == sum(e*c*mid**e for e,c in terms.items())
                    poly = lambda y: sum(c*y**e for e,c in terms.items())
                    assert raw(T,k,lo)==poly(lo) and raw(T,k,hi)==poly(hi)
                    ans *= poly(hi)/poly(lo)
                return ans
            for t in [F(1,16),F(1,8),F(3,16),F(1,2),F(2,3),F(1)]:
                ratio=t**(r-h)*raw(A,r,t)/raw(I,h,t)
                assert ratio*exp_integral(I,h,t)/exp_integral(A,r,t)/t**2 == raw(A,r,0)/raw(I,h,0)
                checks += 1
    return checks


def exponents():
    for h,f,charge in [(0,0,-94),(1,0,-119),(1,1,-363)]:
        assert 4*(1-f)-(h+2)-F(144,25)*(1+f) == F(charge,25)
    assert F(94,25)*F(8,3) == F(752,75)
    assert -F(94,25)+10*F(3,8)==-F(1,100)
    # All site labels, allowing overlapping translates.
    for n,m in product([7, 11, 32], [1, 3, 5]):
        mass = [F(2*(i+1), n*(n+1)) for i in range(n)]
        g = [F(1, 2**min(i, n-i)) for i in range(n)]
        # K^2 is a maximum over exponential translates per patch.
        at = lambda i,j: max(g[(i-j-k)%n] for k in range(m))
        paid = sum(mass[i]*at(i,j) for i in range(n) for j in range(n))
        assert paid <= sum(g)*m*sum(mass)
    return 9


def majorization():
    # Use base-two integer logs, so all determinant products are exact.
    cases = 0
    for n in (2,3,4):
        rows = [a[::-1] for a in combinations_with_replacement(range(-2,3),n)]
        for a,b in product(rows,repeat=2):
            if not all(sum(a[:j])<=sum(b[:j]) for j in range(1,n+1)):
                continue
            for t in range(-4,5):
                c = lambda row: sum(max(0,x-t) for x in row)
                assert c(a)<=c(b)
            assert prod(1+F(2)**x for x in a)<=prod(1+F(2)**x for x in b)
            cases += 1
    return cases


def rank():
    # Quaternionic real subfamily. Take every real scalar tensored with
    # the two-by-two identity. Square the real-block determinant.
    z=s.Symbol('z')
    checks=0
    for r in (2,3):
        I=s.eye(r)
        seed=s.Matrix.vstack(I, 2*I, -2*I)/3
        assert seed.T*seed == I
        B=s.zeros(3*r,r)
        for i in range(r):
            indices = list(range(i*r,(i+1)*r))
            X=seed[indices,:]
            B[indices[0]:indices[-1]+1,i:i+1] = X*(X.T*X).inv()*I[:,i:i+1]
        assert seed.T*B==I
        for perm in range(3):
            E=seed[list(range(r*perm,3*r))+list(range(r*perm)),:]
            P=I*0
            D=s.eye(3*r)-E*E.T
            assert s.expand((D+z*B*B.T).det(method="domain-ge")) == z**r * (E.T*B).det()**2
            # Coefficient of t1...tr in the Gram of the restricted rows.
            t=s.symbols("t0:"+str(r))
            Gram=sum((t[i]*E[i*r:(i+1)*r,:].T*E[i*r:(i+1)*r,:] for i in range(r)),P)
            m=s.Poly(Gram.det(),*t).coeff_monomial(prod(t))
            ordered=sum(E[[i*r+j for i,j in enumerate(idx)],:].det()**2
                        for idx in product(range(r), repeat=r))
            assert ordered==m and (E.T*B).det()**2<=9**r*m
            checks+=1
        # Any extra zero doublet kills the rank-r perturbation.
        D=s.diag(*([0]*(r+1)+[1]*(2*r-1)))
        assert (D+z*B*B.T).det(method="domain-ge")==0
    return checks


if __name__ == "__main__":
    assert __debug__
    print("PASS sector", "odds", odds(), "translated sums", exponents(),
          "log profiles", majorization(), "separated minors", rank())
