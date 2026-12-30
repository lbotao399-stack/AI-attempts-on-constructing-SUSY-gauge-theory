"""Exact integer regression for the Lean centered-lift and seam conventions.
Not a substitute for the universal proofs. Positive endpoint included,
negative endpoint excluded, as Mathlib ZMod.valMinAbs. No floats.
"""

def lift(x, n):
    r = x % n
    return r if r <= n // 2 else r - n


def inside(z, n):
    return -n < 2*z <= n


def strict(z, n):
    return -n < 2*z < n


def step_sign(x, n):
    return -1 if x % n == n // 2 else 1


def path_sign(x, d, n):
    p = 1
    u = x
    if d >= 0:
        for _ in range(d):
            p *= step_sign(u, n)
            u = (u + 1) % n
    else:
        for _ in range(-d):
            u = (u - 1) % n
            p *= step_sign(u, n)
    assert u == (x + d) % n
    return p


def run():
    cases = seamcases = 0
    for n in range(1, 41):
        for x in range(n):
            r = lift(x, n)
            assert inside(r, n)
            assert (not inside(r+1, n)) == (step_sign(x,n) == -1)
            seamcases += 1
            for d in range(-3*n, 3*n+1):
                r1 = lift(x+d, n)
                nw = inside(r+d, n)
                assert nw == (r1 == r+d)
                assert nw == inside(r1-d,n)
                winding, remainder = divmod(r+d-r1, n)
                assert remainder == 0
                s = path_sign(x,d,n)
                assert s == (-1 if winding % 2 else 1)
                if nw:
                    assert s == 1
                # A joint interior endpoint support condition in one component:
                # choose exact finite nonzero values only where both endpoints
                # are strict interior. The translated profile is zero outside
                # the translated support; check BOTH readings when a wrap occurs.
                def f(z):
                    return 1+abs(z) if strict(z,n) and strict(z+d,n) else 0
                g_at_shifted = f(r1-d)
                f_at_original = f(r)
                if not nw:
                    assert f_at_original == g_at_shifted == 0
                assert g_at_shifted == s*f_at_original  # odd label
                assert g_at_shifted == f_at_original    # even label
                cases += 1
    print(f'PASS: {seamcases} exact unit seam checks; {cases} exact lift/zero-extension/signed-path checks (N=1..40, |d|≤3N).')

if __name__ == '__main__':
    run()
