"""Wilson cubic Laurent phases and the first angular lattice and regulator corrections."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial

import sympy as sp
from check_exceptional_plaquette import exponential, multiply

zero = (0,)*5  # four internal momentum components, then the external component
axes = range(4)


def monomial(leg, direction, coefficient):
    phase = [0]*5
    if direction is not None:
        if leg in (1, 2):
            phase[direction] = (-1, 1)[leg-1]
        if leg in (0, 1) and direction == 0:
            phase[4] = (1, -1)[leg]
    return tuple(phase), coefficient


def product(*terms):
    phases, coefficients = zip(*terms)
    exponent = tuple(map(sum, zip(*phases)))
    weight = 1
    for coefficient in coefficients:
        weight *= coefficient
    return exponent, weight


def cubic(i, j):
    """The coefficient of <X,[B,Y]> with axes B=1, X=i, Y=j."""
    result = Counter()
    directions = (1,i,j)
    for first, second in combinations(axes, 2):
        factors = []
        for axis, shift, sign in ((first,None,1),(second,first,1),
                                  (first,second,-1),(second,None,-1)):
            local = {leg:monomial(leg,shift,sign) for leg in range(3) if directions[leg]==axis}
            quantum = {leg:term for leg,term in local.items() if leg in (1,2)}
            background = {leg:term for leg,term in local.items() if leg == 0}
            factors.extend((quantum,background) if sign == 1 else (background,quantum))
        for single, left, right in permutations(range(3)):
            sgn = -int(sp.LeviCivita(single,left,right))
            for a in factors:
                if single not in a:
                    continue
                for b,c in combinations(factors,2):
                    if left in b and right in c:
                        p,w = product(a[single],b[left],c[right])
                        result[p] += Fraction(w*sgn,2)
    # recordingA: exp(ik_i) delta_i1 (exp(-ik_j)-1)
    #             -(exp(i(k_i+p_i))-1) exp(-i(k_j+p_j)) delta_j1.
    if i == 1:
        p,w = product(monomial(2,i,1), tuple_neg(monomial(2,j,1)))
        result[p] += w
        p,w = monomial(2,i,-1)
        result[p] += w
    if j == 1:
        p,w = product(tuple_neg(monomial(1,i,-1)), monomial(1,j,1))
        result[p] += w
        p,w = monomial(1,j,1)
        result[p] += w
    return {p:w for p,w in result.items() if w}


def tuple_neg(term):
    p,w = term
    return tuple(-v for v in p), w


def numerator():
    result = Counter()
    for i in axes:
        for j in axes:
            v = cubic(i,j)
            for p in v.items():
                for q in v.items():
                    exp, coef = product(p, tuple_neg(q))
                    result[exp] -= Fraction(coef,4)
    # Positive one-half times 4 sin^2 k_1.
    result[zero] += 1
    for sign in (-1,1):
        result[0,2*sign,0,0,0] -= Fraction(1,2)
    return result


omega = sp.symbols("w0:4")


def moment(symbol, t_order, radial_order):
    return sp.expand(sum(sp.Rational(v)*(sp.I*p[4])**t_order
                         * (sp.I*sum(p[i]*omega[i] for i in axes))**radial_order
                         / factorial(radial_order) for p,v in symbol.items() if v))


def average(poly):
    result = 0
    for degrees, coefficient in sp.Poly(poly,*omega).terms():
        if any(n % 2 for n in degrees):
            continue
        total = sum(degrees)//2
        numerator = sp.prod(sp.factorial2(i-1) for i in degrees)
        denominator = sp.prod(4+2*j for j in range(total))
        result += coefficient * numerator / denominator
    return sp.factor(result)


def independent_matrix_check():
    generators = [-sp.I*sp.Matrix([[0,1],[1,0]]), -sp.I*sp.Matrix([[0,-sp.I],[sp.I,0]]),
                  -sp.I*sp.diag(1,-1)]
    x,y,b = generators
    # Two full four-component momentum samples, independently multiplying the SU(2) links.
    for values in [(2,3,5,7,11),(5,13,2,7,3)]:
        phases = tuple(map(sp.Integer,values))
        def value(exp):
            return sp.prod(z**m for z,m in zip(phases,exp))
        for i in axes:
            for j in axes:
                directions = (1,i,j)
                color = (b,x,y)
                direct = 0
                for m,n in combinations(axes,2):
                    face = {0:sp.eye(2)}
                    for axis,shift,sign in [(m,None,1),(n,m,1),(m,n,-1),(n,None,-1)]:
                        blocks = [[],[]]
                        for leg in range(3):
                            if directions[leg] == axis:
                                if shift is None:
                                    phase = 1
                                elif leg == 0:
                                    phase = phases[4] if shift == 0 else 1
                                elif leg == 1:
                                    phase = 1/(phases[shift]*(phases[4] if shift==0 else 1))
                                else:
                                    phase = phases[shift]
                                blocks[int(leg==0)].append((leg,sign*phase*color[leg]))
                        for block in (blocks if sign == 1 else reversed(blocks)):
                            face = multiply(face,exponential(block))
                    direct -= face.get(7,sp.zeros(2)).trace()/2
                e = phases[4]
                gf = (int(i==1)*phases[i]*(1/phases[j]-1)
                      -int(j==1)*(phases[i]*(e if i==0 else 1)-1)
                      /(phases[j]*(e if j==0 else 1)))
                assert sp.cancel(direct/(-2)+gf-sum(w*value(p) for p,w in cubic(i,j).items()))==0


def regulator_correction():
    s, eps = sp.symbols("s eps",positive=True)
    # First variation at mass ratio zero, in f(s)=s+eps*s^(-9).
    g = sp.log(s)+eps*s**-10
    primitive = (s**3*sp.diff(g,s,3)/18+s**2*sp.diff(g,s,2)/6 -s*sp.diff(g,s)/3
                 +g/3+s**3*sp.diff(g,s)**3/9)
    orbital = sp.diff(primitive,s)/s
    spin = -4/(s+eps*s**-9)**2
    assert sp.diff(orbital+spin,eps).subs({s:1,eps:0})==sp.Rational(1664,3)


if __name__ == "__main__":
    sym = numerator()
    independent_matrix_check()
    regulator_correction()
    A2,A4 = [moment(sym,0,i) for i in (2,4)]
    B1,B3 = [moment(sym,1,i) for i in (1,3)]
    C0,C2 = [moment(sym,2,i) for i in (0,2)]
    assert A2 == -2*omega[1]**2 and B1 == 0 and C0 == -4
    x = omega[0]
    b4 = sum(w**4 for w in omega)/12
    leading = C0 - 4*x*B1 - 2*A2 + 8*x**2*A2
    next_order = (C2 + 2*b4*C0 - 4*x*B3 + sp.Rational(2,3)*x**3*B1 - 12*b4*x*B1
                  - 2*A4 + x**2*A2 - 6*b4*A2 + 8*x**2*A4
                  - sp.Rational(8,3)*x**4*A2 + 32*b4*x**2*A2 - sp.Rational(1,2))
    assert (A4,B3,C2)==(2*omega[1]**4/3,0,(omega[0]**2+3*omega[1]**2)/2)
    assert average(leading)==-sp.Rational(11,3)
    assert average(next_order)==-sp.Rational(47,120)
    print("32 direct SU(2) cubic checks passed at generic four-component Fourier momenta.")
    print("Raw angular constant, lattice r^2 and regulator lambda^20: -11/3, -47/120, 1664/3.")
