"""Free overlap check of the mass-dependent singleton subtraction.

Free half overlap on an n^4 torus, all axes antiperiodic, physical side 1.
Heights c(p)^2 = (1 + b/r)/2, b = sum(1-cos p) - 1, r^2 = b^2 + sum sin^2 p.
Per momentum, d/dm log p_m = 6 m (1-c^2)/d_c^2, d_c^2 = c^2 + m^2 (1-c^2).
This is a free benchmark; it says nothing about the interacting measure.
"""
import itertools, math, sys

def data(n):
    ax = [(1 - math.cos((2*k+1)*math.pi/n), math.sin((2*k+1)*math.pi/n)**2)
          for k in range(n//2)]                 # +p and -p are equivalent
    for t in itertools.combinations_with_replacement(range(n//2), 4):
        mult = 24
        for v in set(t):
            mult //= math.factorial(t.count(v))
        b = sum(ax[k][0] for k in t) - 1
        s = sum(ax[k][1] for k in t)
        r = math.sqrt(b*b + s)
        # (1+b/r)/2 without cancellation when b < 0
        c2 = (r+b)/(2*r) if b >= 0 else s/(2*r*(r-b))
        yield 16*mult, c2

fail = 0
rows = []
for n in (4, 8, 16, 32, 64):
    rho = 2.0**(-math.ceil(math.sqrt(math.log2(n))))
    m = rho/n
    V = raw = lin = rem = tr = 0
    for w, c2 in data(n):
        e = 1 - c2
        d2 = c2 + m*m*e
        V += w
        tr += 12*w*e
        raw += 6*w*m*e/d2
        lin += 6*w*m*e/c2
        rem += 6*w*m**3*e*e/(c2*d2)             # lin - raw, exactly
    assert V == n**4
    phys = n**3/V                               # dimension three density
    rows.append((n, rho, raw*phys, (lin-raw)*phys, rem*phys))
    fail += not tr >= 6*V/169
    fail += not raw >= 3*m*V/169
    fail += not abs((lin-raw)-rem) <= 1e-9*lin
print('   n      rho   unsubtracted   linear-subtracted remainder')
for n, rho, a, _, c in rows:
    print(f'{n:4d} {rho:8.4f} {a:14.6g} {c:14.6g}')
fail += not rows[-1][2] > 10*rows[0][2]          # grows like rho/a^2
fail += not all(r[4] < r[1]**3*(1+math.log(r[0])) for r in rows)
print('failures', int(fail))
sys.exit(1 if fail else 0)
