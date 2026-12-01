"""Check the Wilson spin trace and the Taylor coefficient in October's momentum routing."""
from sympy import I, Matrix, Rational, diag, diff, expand, eye, factor, integrate, log, pi, simplify, symbols, zeros


def gamma_matrices():
    pauli = (Matrix([[0, 1], [1, 0]]), Matrix([[0, -I], [I, 0]]), diag(1, -1))
    zero = zeros(2)
    identity = eye(2)
    time = zero.row_join(identity).col_join(identity.row_join(zero))
    space = [zero.row_join(-I*m).col_join((I*m).row_join(zero)) for m in pauli]
    return [time, *space]


def check_trace():
    gamma = gamma_matrices()
    for i in range(4):
        for j in range(4):
            assert gamma[i]*gamma[j] + gamma[j]*gamma[i] == 2*int(i == j)*eye(4)
    x, y = symbols("x:4"), symbols("y:4")
    a, b, w, v = symbols("a b w v")
    left = w*eye(4) - I*sum((m*z for m, z in zip(gamma, x)), zeros(4))
    right = v*eye(4) - I*sum((m*z for m, z in zip(gamma, y)), zeros(4))
    vertex = a*gamma[1]-I*b*eye(4)
    product = sum(i*j for i, j in zip(x, y))
    expected = (2*a**2*x[1]*y[1]-(a*a+b*b)*product
                +2*a*b*(w*y[1]+v*x[1])-(a*a-b*b)*w*v)
    assert expand(-(left*vertex*right*vertex).trace()/4 - expected) == 0


def check_shell():
    B, x, y, t = symbols("B x y t", nonzero=True)
    bubble = 2*(2*y**2-B-t*x)/(B*(B+2*t*x+t**2))
    pole = 2*(B**-2 - 2*(x**2+y**2)/B**3 + 8*x**2*y**2/B**4)
    assert factor(diff(bubble,t,2).subs(t,0)/2-pole) == 0
    pure = 4*(y**2/B**3-4*x**2*y**2/B**4-B**-2)
    assert factor(pure+pole+2*(B**-2+2*x**2/B**3)) == 0
    square, mixed = Rational(1, 4), Rational(1, 24)
    pure_coefficient = 4*(square-4*mixed-1)/8
    matter_coefficient = 2*(1-4*square+8*mixed)/8
    assert (pure_coefficient, matter_coefficient, pure_coefficient+matter_coefficient) == (
        -Rational(11,24), Rational(1,12), -Rational(3,8))


def check_radial_costs():
    r, mu, t = symbols("r mu t", positive=True)
    inner = integrate(r**3/(r+1)**4, (r, 0, 1))
    assert simplify(inner-log(2)+Rational(2, 3)) == 0
    middle = integrate(1+mu**2/r**3, (r, mu, 1))
    assert simplify(middle-(1-mu+(1-mu**2)/2)) == 0
    assert integrate(1/r, (r, 1, 2*pi)) == log(2*pi)
    assert simplify(integrate(1+t**6/r**3, (r, t**2, 2*t**2))/8 - 11*t**2/64) == 0
    assert simplify(integrate(r, (r, t**2, 2*t**2))/8 - 3*t**4/16) == 0


if __name__ == "__main__":
    check_trace()
    check_shell()
    check_radial_costs()
    print("PASS: 16 Clifford relations, full Wilson spin trace, transverse Taylor coefficient,"
          " pointwise cancellation, three shell coefficients and five exact radial costs.")
