"""Two exact finite counterexample families for possible uniformity arguments.

The rational script verifies the scalar identities and inequalities used
in the asymptotic proof. These models are not lattice gauge ensembles.
"""
from collections import Counter
from fractions import Fraction as F
from math import comb

count = Counter()


def test(label, statement):
    if not statement:
        raise AssertionError(label)
    count[label] += 1


def global_test():
    # A deterministic half-height law and independent hidden zero quartets
    # give exactly the same total polynomial, including every coefficient.
    for K in range(4, 28):
        for u in [F(-1, 11), F(0), F(1, 19), F(1), F(8, 3)]:
            det = ((1+u)/2)**K
            hidden = sum(comb(K, L)*u**L for L in range(K+1)) / F(2)**K
            test("identical polynomials", det == hidden)
            for d in [F(1), F(1, 19), F(0)]:
                test("mixture invariance", det == (1-d)*det+d*hidden)
        for m2 in [F(1, 123), F(1, 256), F(1, 2**27)]:
            p = m2/(1+m2)
            prob = [comb(K, L)*p**L*(1-p)**(K-L) for L in range(K+1)]
            test("original mass", sum(prob) == 1)
            test("fourth factorial", sum(x*comb(L, 4) for L, x in enumerate(prob)) ==
                 comb(K, 4)*p**4)
            for L in range(4, K+1):
                test("tail factor", L*L <= 16*comb(L, 4))


def counterexamples():
    # K = a^-4. The proof uses the uniform elementary inequalities only.
    for R in range(4, 65):
        K = 2**(4*R)
        v = F(1, (R*2**R)**2)
        m2 = v**3
        X = K*v
        d = 1/X**4
        test("scale", 0 < m2 < v < 1 and 0 < d < 1)
        test("bulk", K*v**2 == F(1, R**4))
        test("disk", K*(4*v)**2/(2*(1-4*v)) <= F(9, R**4))
        test("zero sector", K*m2 <= F(1, 2))
        test("binomial lower", comb(K, 4)*2**4*24 >= K**4)
        test("nonnegligible fourth", d*comb(K, 4)*v**4 >= F(1, 384))
        test("balanced mixture", d*X**4 == 1)
        test("lower full", d*comb(K, 5)*v**5 >= X/(32*120))
        test("degree upper", d*sum((2*X)**k for k in range(4)) <= 15)
        test("high tail", d*X**4*16*16*2 == 512)
        # Exactly four formerly zero quartets cross later than a scale
        # tending to infinity. Test the exact rational count before and after.
        def mean(j):
            z = v*v/F(2**j)
            return 16*z/(m2*m2+z)+(4*K-16)*z/(1+z)
        test("moving support", mean(R) > 16)
        J = (4*K).bit_length() + (1//(m2*m2)).bit_length()
        test("terminal", mean(J) <= 16)
        a, b = R, J
        while b > a+1:
            j = (a+b)//2
            if mean(j) > 16:
                a = j
            else:
                b = j
        test("late crossing", b > R and mean(b) <= 16 < mean(b-1))
        # Even a rare law can cost an unbounded degree-16 comparison,
        # with the identical polynomial including its compensated disk.
        test("alternate mixture", F(1, X**3)*comb(K, 4)*v**4 >= X/384)


if __name__ == "__main__":
    global_test()
    counterexamples()
    print("PASS", sum(count.values()), "rational checks")
    print(dict(sorted(count.items())))
