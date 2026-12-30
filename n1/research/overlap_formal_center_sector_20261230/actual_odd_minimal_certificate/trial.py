"""A rational trial on the two signed 400-clock planes."""
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")
planes = runpy.run_path(str(Path(__file__).with_name('planes.py')))
S, M = planes['S'], planes['M']
cs = planes['cosines']()
assert M == 400
R = 32
P = 128**(R*R)


def g(k):
    k = min(k % M, -k % M)
    return 127**(k*k)*128**(R*R-k*k) if k <= R else 0


def cos(k):
    return cs[min(k % M, -k % M)]


def trial():
    # P*g_true = g. Residual integers are in units 1/(128*S*P).
    norm = b2 = r2 = wrong = 0
    for n in range(M):
        x, back, fwd = g(n), g(n-1), g(n+1)
        a, b = cos(n)
        u, v = cos(100-n)
        shift = 64*S*(back-fwd)
        diag = S*(255*x-64*(back+fwd))
        scalar = (diag-128*b*x, diag-128*a*x)
        skew = (shift-128*v*x, shift-128*u*x)
        reversed_skew = (shift+128*u*x, shift+128*v*x)
        assert scalar[0] <= scalar[1] and skew[0] <= skew[1]
        b2 += max(z*z for z in scalar)
        r2 += max(z*z for z in skew)
        if reversed_skew[0] * reversed_skew[1] > 0:
            wrong += min(z*z for z in reversed_skew)
        norm += x*x
    assert norm >= P*P
    d = (128*S)**2*norm
    assert b2*10**8 < d and r2*10**6 < d
    assert 8*(b2+r2)*100000 < d
    assert wrong*100 > d
    def upper(a):
        return (10**12*a+d-1)//d
    print("Trial g=(127/128)^(n^2), |n|<=32, c=63/64")
    print(f"Single plane squared bounds, units 10^-12: scalar {upper(b2)}, skew {upper(r2)}")
    print(f"Two-sided relative residual squared <= {upper(8*(b2+r2))} * 10^-12 < 1/100000")
    print("Reversing the skew sign costs >1/100 in single-plane squared norm")


if __name__ == '__main__':
    trial()
