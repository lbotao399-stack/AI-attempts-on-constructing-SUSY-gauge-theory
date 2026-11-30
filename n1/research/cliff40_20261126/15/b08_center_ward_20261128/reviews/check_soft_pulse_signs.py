"""Original spin traces, exact pulse algebra, and a high-precision physical-period replay."""

import sys
from pathlib import Path

import mpmath as mp
import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "physical_period"))
from check_flux import B, E, minus, plus, space, time
from check_pulse_orbit import correlations


def check_spin_and_ratio():
    mass_part, time_part = sp.symbols("mass_part time_part", real=True)
    column = ((mass_part + time_part) * plus + (mass_part - time_part) * minus) / 2

    def traces(sink, source):
        return tuple(sp.expand(-sp.trace(proj * sink * column * source))
                     for proj in (sp.eye(4), time))

    assert traces(B, B) == (2 * mass_part, 2 * time_part)
    assert traces(B * time, B) == (2 * time_part, 2 * mass_part)
    assert traces(space[2], E) == (-2 * time_part, 2 * mass_part)
    assert traces(E * time, E) == (2 * time_part, -2 * mass_part)
    for n in (36, 39, 48):
        for early in (sp.S.Zero, sp.S.One):
            assert correlations(n, early) == [early / (4*n), 0, sp.Rational(1, 4*n)]

    wb, w1, w2 = sp.symbols("wb w1 w2")
    fraction = (wb+w1)/(1+wb*w1) - (wb+w2)/(1+wb*w2)
    assert sp.cancel(fraction - (1-wb**2)*(w1-w2)/((1+wb*w1)*(1+wb*w2))) == 0
    num1, den1, num2, den2, target = sp.symbols("num1 den1 num2 den2 target")
    weight = -(num1-target*den1)/(num2-target*den2)
    assert sp.cancel(num1+weight*num2-target*(den1+weight*den2)) == 0
    assert sp.cancel(den1+weight*den2 + den1*(num1/den1-num2/den2)/(num2/den2-target)) == 0


def physical_rows(n, mode, mass_sign):
    """Return N exp(2Mt) times both original products in epsilon**4 units."""
    m = mp.mpf(mass_sign)/2592
    rest = abs(mp.log1p(m))
    t = n // 3

    def propagator(index, shift):
        p = 2*index*mp.pi/n
        a = 2+m-mp.cos(p)
        c = (a*a+1+mp.sin(p)**2)/(2*a)
        energy = mp.acosh(c)
        normal = a*(1+mp.exp(-n*energy))
        forward = mp.exp(-(energy-rest)*t-shift*energy)/normal
        backward = mp.exp(-(2*energy-rest)*t+shift*energy)/normal
        v = forward+backward
        j = (forward-backward)/(2*mp.sinh(energy))
        return 1+mp.cos(p), (a-c)*2, 2*mp.sinh(energy), j, v

    sb, db, yb, jb, vb = propagator(1, 0)
    mass = (2*sb*db*jb, 2*sb*vb)
    super_plus_mixing = (-sb*yb*yb*jb, -sb*db*vb)
    early = int(mode == 1)
    se, de, _, jl, vl = propagator(mode, -1)
    _, _, _, jr, vr = propagator(mode, 1)
    mixing = (-se*(vr-early*vl)/4, se*de*(jr-early*jl)/4)
    num = super_plus_mixing[1]*mixing[0] - super_plus_mixing[0]*mixing[1]
    den = mass[0]*mixing[1] - mass[1]*mixing[0]
    return num, den


def check_limits(n, mass_sign):
    m = mp.mpf(mass_sign)/2592
    rest = abs(mp.log1p(m))
    h = mp.sinh(rest)
    num1, den1 = physical_rows(n, 1, mass_sign)
    num2, den2 = physical_rows(n, 2, mass_sign)
    assert den1 < 0 < den2
    separation = n**4*(num1/den1-num2/den2)
    assert abs(separation/(mass_sign*6*mp.pi**4/h**3)-1) < mp.mpf("0.001")
    for target in (-h/2, mp.mpf(0), h/2):
        weight = -(num1-target*den1)/(num2-target*den2)
        den = den1+weight*den2
        num = num1+weight*num2
        predicted = 48*mp.pi**4/((1+m)**2*h**2*(h-mass_sign*target))
        assert den > 0 and weight > 0
        assert abs(n**4*den/predicted-1) < mp.mpf("0.001")
        assert abs(num/den-target) < mp.mpf("1e-65")
        assert abs(weight/(2*h*mp.exp(rest))-1) < mp.mpf("0.001")



def check_mass_cap():
    mass, b = sp.symbols("mass b")
    a = 1+mass+b
    sine_sq = 2*b-b**2
    root = sp.sqrt(1+sine_sq)-1-b
    assert sp.simplify(root+2*b**2/(1+b+sp.sqrt(1+sine_sq))) == 0
    assert sp.expand(a**2-1-sine_sq-(mass-root)*(a+sp.sqrt(1+sine_sq))) == 0
    expected_slope = 1+mp.tanh(mp.pi/3)**2
    for n in (36, 39, 3*10**6, 3*10**7):
        p = 2*mp.pi/n
        b = 1-mp.cos(p)
        sine_sq = mp.sin(p)**2
        exact_root = -2*b**2/(1+b+mp.sqrt(1+sine_sq))

        def ratio(m):
            a = 1+m+b
            c = (a*a+1+sine_sq)/(2*a)
            energy = mp.acosh(c)
            y = 2*mp.sinh(energy)
            d = a-(1+sine_sq)/a
            t = n//3
            def spin(u):
                forward = mp.exp(-u*energy)
                backward = mp.exp(-(n-u)*energy)
                normal = a*(1+mp.exp(-n*energy))
                return (forward+backward)/normal, (forward-backward)/(normal*y)
            v, j = spin(t)
            v_after, j_after = spin(t+1)
            den = v*v_after+d*d*j*j_after
            assert den > 0
            return d*(v*v_after+y*y*j*j_after)/(2*den)

        assert abs(ratio(exact_root)) < mp.mpf("1e-95")
        if n > 100:
            assert ratio(-mp.mpf(1)/2592) < 0 < ratio(mp.mpf(1)/2592)
            assert abs(n**4*exact_root/(-4*mp.pi**4)-1) < mp.mpf("1e-6")
            assert abs(n**4*ratio(0)/(4*mp.pi**4*expected_slope)-1) < mp.mpf("1e-5")
            assert abs(mp.diff(ratio, exact_root)/expected_slope-1) < mp.mpf("1e-5")


if __name__ == "__main__":
    check_spin_and_ratio()
    with mp.workdps(110):
        check_mass_cap()
        for period in (3*10**9, 3*10**10):
            for mass_sign in (-1, 1):
                check_limits(period, mass_sign)
    print("Exact spin, pulse, and ratio identities passed. The two-mode comparisons and one-mode mass-cap thermal replays passed.")
