"""Exact arithmetic and finite incidence checks for geometry.md and islands.md."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def interpolation():
    # Verify the characteristic polynomial by five exact evaluations.
    for t in range(5):
        p = 0
        for perm in permutations(range(4)):
            sign = (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
            p += sign*prod(t if i == j else (1 if j < i else -1) for i, j in enumerate(perm))
        assert p == t**4 + 6*t**2 + 1

    d = F('.009')
    cap = F('.0084')
    assert 2 < F('1.41422')**2
    # h(y)/y <= 1+y^2 for y <= d by (1+t)^2(1-t/4) >= 1.
    assert F(7,4) + d**2/2 - d**4/4 > 0
    assert 2+d**2 <= 3
    # Discrete face radial Hessian and mixed coefficients.
    f = d*(3+2*d**2)
    assert (1+F('1.41422')+2*f)*(1+d**2)**2 < F('2.48')
    assert (1+d**2)**2*(1+2*d**2)/6 <= 2
    assert (1+d**2)*(1+2*d**2) <= F('1.24')
    assert F('1.24') + 2*d <= F('1.27') and 3*d <= F('1.27')
    assert (1 + F('1.27')*d)**4 < F('1.05')
    assert F('1.05')*cap < d
    assert (F('.184') - cap**2)**2 > F(1,30)
    assert 4*F('1.24')*F('.184') < F('.913')
    # Upper bounds at right endpoint after dividing out d, with
    # nonnegative polynomial coefficients in each of these two checks.
    a, b = 1+3*d*d, F('.913')*d
    assert a*a+a*b+b*b < 1+d
    assert (1+F('1.05')*cap)**4 <= 1+5*cap
    assert 2/(1+F(5,120)) == F(48,25)
    assert (F(48,25)*3-4)*F(2,3) == F(88,75)
    # Enlarged-cap A09 extension.
    e = 2*cap
    assert F(5,4)*e == F('.021')
    assert F('1.001')**2*(1-F('.021')**2/4) >= 1
    assert F('1.001')/3 < F(17,50)
    assert 13*e <= F(1,4)
    assert 2*(F('1.001')*F(5,4))**2 < F(13,4)
    assert F(17,50)**2+F(13,2)*e < F(1,4)
    assert (4*F('1.001')*F('.021'))**2 < 1-30*F('.021')
    assert e/4**4 < F(1,960)


def atan_interval(x):
    s = sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(8))
    return s, s+x**17/17


def counts():
    # Machin's formula, with alternating bounds for each arctangent.
    low5, high5 = atan_interval(F(1,5))
    low239, high239 = atan_interval(F(1,239))
    lo = 16*low5 - 4*high239
    hi = 16*high5 - 4*low239
    assert F('3.141592653') < lo < hi < F('3.141592654')
    assert lo**2 > F(9869604,10**6)
    # Bound 2*47*theta using theta=2 asin(1/240).
    assert (4*47*F(1,240))**2 < (1-F(1,240)**2)*(lo/4)**2
    for pi_bound in (lo, hi):
        cost = F(48,25)*pi_bound**2
        assert 11368 < 600*cost-1 < 11369
        assert 109149 < (28800*cost-1)/5 < 109150
        assert 16*comb(17,4) < 2400*cost <= 16*comb(18,4)
        assert 16*comb(20,4) < 4800*cost <= 16*comb(21,4)
    assert sum(2**j*comb(3,j)*comb(47,j) for j in range(4)) == 142975


axes = range(4)
planes = list(combinations(axes, 2))


def moved(x, i, step, side):
    return tuple((a + (step if i == j else 0)) % side for j, a in enumerate(x))


def incidence():
    faces, cubes = {}, {}
    for x in product(range(4), repeat=4):
        for i in axes:
            faces[x, i] = {(moved(x, j, k, 4), min(i,j), max(i,j))
                           for j in axes if j != i for k in (0,-1)}
            cubes[x, i] = {tuple((v-b) % 4 for v, b in zip(x, shift))
                           for shift in product(range(2), repeat=4) if shift[i] == 0}
    ref = ((0,)*4, 0)
    adjacent = [e for e in faces if e != ref and faces[ref] & faces[e]]
    assert len(faces[ref]) == 6 and len(cubes[ref]) == 8
    assert len(adjacent) == 18 and min(len(cubes[e] & cubes[ref]) for e in adjacent) == 4
    # A primitive of each pulled-back basis face cochain on the double
    # cover of side two. Linearity then covers the 64 combinations.
    for i, j in planes:
        def primitive(x):
            return int(x[i] >= 2 and x[j] % 2 == 1)
        for x in product(range(4), repeat=4):
            for k, l in planes:
                y = primitive(x)
                coboundary = ((l == j)*(primitive(moved(x,k,1,4))-y)
                              -(k == j)*(primitive(moved(x,l,1,4))-y)) % 2
                assert coboundary == int((k,l) == (i,j) and x[i] % 2 == x[j] % 2 == 1)


def pf(m):
    a,b,c,d,e,f = m
    return a*f-b*e+c*d


def bundles():
    n = {1:0, 2:0}
    for bits in product((0,1), repeat=6):
        h = pf(bits) % 2
        for tau, chi in product((-1,1), repeat=2):
            r = h+2
            q = abs(chi*r-tau*h)//2
            n[q] += 1
            if not any(bits):
                assert q == 1
                continue
            a,b,c,d,e,f = bits
            m = [a, b if a*f else -b, -c if a*f != b*e else c, d,e,f]
            assert pf(m) == h
            if tau < 0:
                m[:3] = [-i for i in m[:3]]
            assert pf(m) == tau*h
            i = next(i for i, b in enumerate(bits) if b)
            far = m.copy()
            far[5-i] += (chi*r-tau*h)*(-1)**min(i,5-i)*m[i]
            assert pf(far) == chi*r and max(map(abs,far)) <= 5
            assert tuple(x % 2 for x in far) == bits
            line = [(x-y)//2 for x,y in zip(m,far)]
            other = [x+y for x,y in zip(line,far)]
            # The product of line classes by polarization of Pf.
            c2 = pf(m)-pf(line)-pf(other)
            assert 2*c2 == pf(m)-pf(far) and abs(c2) == q
    assert n == {1:200, 2:56}
    return n


def shell():
    def step(x, i, k):
        return tuple(v+(k if j==i else 0) for j,v in enumerate(x))
    for L in (1,2,3,4):
        S=set()
        for x in product(range(-L,L+1),repeat=4):
            for i in axes:
                if x[i]==L:
                    S.add((x,i))
                elif x[i]==-L:
                    S.add((step(x,i,-1),i))
        assert len(S)==8*(2*L+1)**3
        R={tuple(x[j]-b[j] for j in axes) for x,i in S
           for b in product(range(2),repeat=4) if b[i]==0}
        assert len(R)==(2*L+2)**4-(2*L)**4
        # Area, no crossing links on the boundary, signed Stokes sum
        # for an integer cochain with both signs.
        div=0
        flux=[]
        side=lambda x,i: (-1)**(i+sum(x)%2)*(x[i]**2+3*x[i]+i)
        for c in R:
            for i,k in product(axes,(-1,1)):
                base=step(c,i,int(k==1))
                div+=k*side(base,i)
                if step(c,i,k) not in R:
                    flux.append(k*side(base,i))
                    for b in product(range(2),repeat=4):
                        if b[i]:
                            continue
                        x=tuple(t+d for t,d in zip(base,b))
                        assert all((x,j) not in S for j in axes if j!=i and not b[j])
        assert len(flux)==8*((2*L+2)**3+(2*L)**3)
        assert div==sum(flux)
        assert div**2<=len(flux)*sum(v*v for v in flux)
        assert len(flux)<=64*len(S)
    return 4


if __name__ == "__main__":
    interpolation()
    counts()
    incidence()
    print("PASS G1-G6 arithmetic, incidence, primitive; I1 signed classes", bundles())
    print('PASS F6-F7 cubical shell and boundary records',shell())
