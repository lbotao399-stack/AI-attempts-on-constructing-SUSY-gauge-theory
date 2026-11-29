"""Exact algebra for the normalized probe response and two finite Wilson numerators."""
import sympy as sp


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every symbolic identity is checked.")
    u, v, moment, weight, zeta = sp.symbols("u v moment weight zeta")
    def offset(parameter):
        return 24*moment/(12-6*parameter+24*weight)
    leading_c2 = (1-u)*(12+24*weight)+u*(6+24*weight)
    leading_minus_s2 = ((1-u)*(12*zeta+24*(zeta*weight+moment))
                        + u*(6*zeta+24*(zeta*weight+moment)))
    assert sp.factor(leading_minus_s2/leading_c2-zeta-offset(u)) == 0
    assert sp.factor(sp.diff(offset(u),u)-144*moment/leading_c2**2) == 0
    divided = 144*moment/((12-6*u+24*weight)*(12-6*v+24*weight))
    assert sp.factor((offset(u)-offset(v))/(u-v)-divided) == 0
    assert sp.factor(offset(0)-24*moment/(12+24*weight)) == 0
    assert sp.factor(offset(1)-24*moment/(6+24*weight)) == 0
    assert sp.factor(offset(sp.Rational(1,2))-48*moment/(18+48*weight)) == 0

    e_scalar, b_scalar, e_dx, b_dx, mixed_dy = sp.symbols(
        "e_scalar b_scalar e_dx b_dx mixed_dy")
    for projection, tau, current, target in (
        ("electric", (-e_dx, e_scalar), (e_dx-mixed_dy, -e_scalar), e_scalar*mixed_dy),
        ("magnetic", (-mixed_dy, 0), (-b_dx+mixed_dy, -b_scalar), b_scalar*mixed_dy)):
        assert sp.expand(current[1]*tau[0]-current[0]*tau[1]-target) == 0, projection
    print("Complete probe coefficient, derivative, divided difference, three reference "
          "values and both finite numerator factorizations pass.")


if __name__ == "__main__":
    main()
