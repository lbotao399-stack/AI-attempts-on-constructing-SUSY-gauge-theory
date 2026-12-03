"""Exact free-mode checks of the coefficients in reference_flat.md (SymPy 1.14)."""
import sympy as sp


def trace_checks():
    # Two paired coherent modes.  E fixes the pairing shear while b varies.
    # The two odd occupations carry opposite torus-holonomy phases.
    b = sp.symbols("b", positive=True)
    checks = 0
    for ws, sine in [(sp.Rational(2, 5), sp.Rational(4, 5)),
                     (sp.Rational(4, 5), sp.Rational(2, 5) * sp.sqrt(6)),
                     (sp.Integer(0), sp.Integer(0))]:
        assert sine**2 == 2*ws - ws**2
        shear = sp.eye(4)
        shear[0, 3] = sine
        holes = sp.diag(2, 1, 1, 0)
        for nt in (2, 3, 4, 5):
            for phase in (sp.Integer(1), sp.I, (3 + 4*sp.I)/5, sp.Integer(-1)):
                twist = sp.diag(1, phase, sp.conjugate(phase), 1)
                # theta = pi + arg(phase) includes the original AP sign.
                shift = sp.zeros(nt)
                for i in range(nt-1):
                    shift[i, i+1] = 1
                shift[nt-1, 0] = -phase
                wilson_sum = shift + shift.conjugate().T
                gap = (b*b + 1 + sine*sine) * sp.eye(nt) - b * wilson_sum
                # Cyclic determinant of the temporal Wilson square.
                energy = (b*b + 1 + sine*sine)/(2*b)
                zpoly = sp.cancel(2*b**nt*(sp.chebyshevt(nt, energy) + sp.re(phase)))
                assert sp.cancel(gap.det() - zpoly) == 0
                for mass in (sp.Rational(-1, 11), sp.Rational(1, 13), sp.Integer(0)):
                    x = 1 + mass
                    B = x + ws
                    middle = sp.diag(B*B, B, B, 1)
                    fock = shear * middle * shear.T
                    z = sp.expand_complex(sp.trace(fock**nt * twist)).simplify()
                    assert z == zpoly.subs(b, B)
                    if z == 0:
                        assert mass == 0 and ws == 0 and phase == -1
                        continue
                    total = sp.trace((2*B*sp.eye(nt) - wilson_sum)
                                     * gap.subs(b, B).inv()) / nt
                    # First additive mass derivative and the same-slice
                    # Q_1-D_1^2 relative mark, computed from the Fock trace.
                    mean_holes = sp.trace(fock**(nt-1) * shear * middle
                                          * holes * shear.T * twist) / z
                    assert sp.simplify(total - mean_holes/B) == 0
                    contact = mean_holes * (x/B - x*x/(B*B))
                    assert sp.simplify(contact - (x*ws/B)*total) == 0
                    checks += 1
    return checks


def massless_checks():
    w = sp.symbols("w0:4")
    total = sum(w)
    square = total**2 + sum(2*x - x*x for x in w)
    pairs = sum(v*y for i,v in enumerate(w) for y in w[i+1:])
    assert sp.expand(2*total - square + 2*pairs) == 0
    # Two charged colors; each has spin half-trace 2/m at p=0.
    n, m = sp.symbols("N m", positive=True)
    assert sp.cancel((4/(m*n**4) - 4/(m*(2*n)**4))*m*n**4) == sp.Rational(15,4)


if __name__ == "__main__":
    massless_checks()
    print(f"{trace_checks()} invertible free Fock/grid slope and contact cases;"
          " singular periodic zero modes identified; massless symbol and"
          " two-period zero-mode coefficient exact: PASS")
