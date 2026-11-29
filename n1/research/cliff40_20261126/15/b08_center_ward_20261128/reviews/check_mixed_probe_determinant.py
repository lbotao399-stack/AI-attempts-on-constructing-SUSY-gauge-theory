"""Exact algebra and rational constants for the mixed determinant estimate."""
from fractions import Fraction
import sympy as sp


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every algebraic identity is checked.")
    m, w, square = sp.symbols("m w square")
    b0, b = 1+m, 1+m+w
    scalar = (w*w+square+2*m*(1+w)+m*m)/(2*b)
    scalar0 = (2*m+m*m)/(2*b0)
    assert sp.factor(2*b*b0*(scalar-scalar0)-b0*(w*w+square)-m*m*w) == 0
    cf = 1+((m+w)**2+2*w-square)/(2*b)
    assert sp.factor(2*b*(cf-1-w)-(m*m-w*w-square)) == 0
    assert sp.factor(2*b*b0*(cf-1-m*m/(2*b0))
                     -(2*b0*b0-m*m)*w-b0*(w*w-square)) == 0

    u, ex, bx, cross, de, mixed, az_e, az_b, da_e = sp.symbols(
        "u ex bx cross de mixed az_e az_b da_e")
    e = (-az_e, ex+cross, -de, da_e)
    h = (az_b, bx+cross, -mixed, 0)
    det = lambda row: row[0]*row[3]-row[1]*row[2]
    mixture = tuple((1-u)*a+u*b for a,b in zip(e,h))
    joint = az_b*da_e+(bx+cross)*de+(ex+cross)*mixed
    assert sp.expand(det(mixture)-(1-u)**2*det(e)-u**2*det(h)-u*(1-u)*joint) == 0
    eps = Fraction(1,2592)
    assert eps*(2-eps)/(2*(1-eps)) < Fraction(1,2000)
    assert eps**2/(2*(1-eps)) < Fraction(1,1000)
    assert Fraction(7,9)**2/Fraction(1001,1000) > Fraction(3,5)
    assert sp.expand((1-u)**2+sp.Rational(3,5)*u**2-sp.Rational(3,8)
                     -sp.Rational(8,5)*(u-sp.Rational(5,8))**2) == 0
    print("Signed Wilson scalar, mixed determinant and uniform 3/8 axial constants pass.")


if __name__ == "__main__":
    main()
