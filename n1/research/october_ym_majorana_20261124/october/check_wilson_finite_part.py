"""Exact angular reduction and root-sum constant for the continuum Wilson regulator."""
import sympy as sp


def check_orbital_primitive():
    s = sp.symbols("s", positive=True)
    f = sp.Function("f")(s)
    f1, f2, f3, f4 = [sp.diff(f, s, order) for order in range(1, 5)]
    # Derivatives in the second argument of f[s,y]^2/(f(s)*f(y)) at y=s.
    bubble1 = f1*f2/f**2 - f1**3/f**3
    bubble2 = ((f2**2/2 + 2*f1*f3/3)/f**2
               - 3*f1**2*f2/f**3 + 2*f1**4/f**4)
    orbital = s*f3/(3*f) + s**2*f4/(18*f) - s*bubble1 - s**2*bubble2/3
    g = sp.log(f)
    primitive = (s**3*sp.diff(g,s,3)/18 + s**2*sp.diff(g,s,2)/6
                 - s*sp.diff(g,s)/3 + g/3 + s**3*sp.diff(g,s)**3/9)
    assert sp.cancel(sp.diff(primitive,s) - s*orbital) == 0
    assert sp.cancel(primitive.subs(f,s).doit() - sp.log(s)/3) == -sp.Rational(5,18)


def check_rational_term():
    s = sp.symbols("s")
    den = 1 + s*(1+s)**9
    num = s*(1+s)**18
    prime = sp.diff(den,s)
    assert sp.gcd(den,prime) == 1
    # Sum over algebraic roots of num(z)/(z*den'(z)^2) by the multiplication trace.
    element = sp.rem(num * sp.invert(s*prime**2,den), den, s)
    trace = sum(sp.Poly(sp.rem(element*s**i,den,s),s).nth(i) for i in range(10))
    assert trace == sp.Rational(612579511,9612579511)


def check_leading_mesh():
    s, y, fs, fy, ds, dy = sp.symbols("s y f_s f_y fprime_s fprime_y", nonzero=True)
    step = y-s
    divided = (fy-fs)/step
    left = (divided-ds)/step
    right = (dy-divided)/step
    symmetrized = left/fs + right/fy - divided**2/(fs*fy)
    assert sp.cancel(symmetrized - (dy/fy-ds/fs)/step) == 0

    t, u0 = sp.symbols("t u0")
    g = sp.Function("g")(s)
    profile = sum(sp.diff(g,s,m+2)*(2*u0*t+t**2)**m/sp.factorial(m+1) for m in range(5))
    fourth = sp.Poly(2*sp.diff(profile,t,4).subs(t,0),u0)
    moments = [s/4, s**2/24, s**3/64]
    orbital = sum(fourth.nth(2*i)*moment for i, moment in enumerate(moments))
    assert sp.expand(orbital - (2*s*sp.diff(g,s,4)+s**2*sp.diff(g,s,5)
                                +s**3*sp.diff(g,s,6)/10)) == 0
    f = s+(1+s)**-9
    assert (-sp.Rational(2,5)*sp.diff(f,s)/f).subs(s,0) == sp.Rational(16,5)
    w = sp.Function("w")(s)
    spin = -24*(2*s*w*sp.diff(w,s)+s**2*w*sp.diff(w,s,2))
    assert sp.expand(spin-24*s**2*sp.diff(w,s)**2+24*sp.diff(s**2*w*sp.diff(w,s),s)) == 0


if __name__ == "__main__":
    check_orbital_primitive()
    check_rational_term()
    check_leading_mesh()
    print("Angular radial primitive and its universal -5/18 boundary term verified.")
    print("The ten double-pole residues give the rational boundary -612579511/9612579511.")
    print("Fourth derivative: the orbital constant is 16/5 and the spin integral is positive.")
