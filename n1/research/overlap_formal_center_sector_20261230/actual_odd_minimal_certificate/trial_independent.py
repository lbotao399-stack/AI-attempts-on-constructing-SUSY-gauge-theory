"""Independent integer interval check of the two-sided Wilson trial at side 20.

In each AP clock basis U e_n = exp(-i*pi*n/200) e_n and V e_n = e_{n+1}.
The gamma identities in SpinSelector.lean reduce the skew terms on e_2 to
i*gamma_0 e_2 and i*gamma_2 e_2 times h. Those two vectors and e_2 are
orthonormal. A* reverses the skew terms. The scalar terms are unchanged.
Run with python3 -I -B trial_independent.py.
"""
from fractions import Fraction as Q
from math import factorial

# atan(1/2)+atan(1/3)=pi/4 by the addition formula in (0,pi/2).
# Alternating partial sums with an even number of terms bound from below.
def atan_unit(k, terms):
    return sum(Q((-1)**j, (2*j+1)*k**(2*j+1)) for j in range(terms))

S = 10**22
floor = lambda r: r.numerator // r.denominator
ceil = lambda r: -floor(-r)
lo = Q(floor(4*S*(atan_unit(2,44)+atan_unit(3,44))), S)
hi = Q(ceil(4*S*(atan_unit(2,45)+atan_unit(3,45))), S)
assert 3 < lo < hi < Q(22,7) and hi-lo <= Q(2,S)

def trig(n, sine):
    # Both Taylor series alternate with decreasing terms on [0,1].
    # Sine increases and cosine decreases there.
    a,b = lo*abs(n)/200,hi*abs(n)/200
    assert 0 <= a <= b < 1
    def poly(x, terms):
        return sum((-1)**j * x**(2*j+sine) / factorial(2*j+sine)
                   for j in range(terms))
    if not sine:
        a,b = b,a
    lower,upper = floor(S*poly(a,10)),ceil(S*poly(b,11))
    assert 0 <= upper-lower <= 30
    return (-upper,-lower) if sine and n < 0 else (lower,upper)

# No truncation of g inside [-32,32]. All g have denominator H.
H = 128**1024
def g(n):
    return 127**(n*n) * 128**(1024-n*n) if abs(n) <= 32 else 0

# A+c has scalar part L_p in each plane and an extra (c-1)/2 per
# plane. h(n) = (g(n-1)-g(n+1))/2 - sin(pi*n/200)g(n).
# a,h use denominator S*H. Include each one-step neighbor of the cutoff.
grid = range(-33,34)
a,h,bad = {},{},{}
for n in grid:
    m,z,p = g(n-1),g(n),g(n+1)
    a[n] = tuple((2*S - S//128 - cos)*z - (S//2)*(m+p)
                 for cos in reversed(trig(n,False)))
    h[n] = tuple((S//2)*(m-p) - sin*z for sin in reversed(trig(n,True)))
    bad[n] = tuple((S//2)*(m-p) + sin*z for sin in trig(n,True))

def square(interval):
    low,high = interval
    assert low <= high
    return (0 if low <= 0 <= high else min(low**2,high**2),
            max(low**2,high**2))

# Sum the full 67 x 67 support directly. z is the unnormalized
# squared norm of g tensor g in units H^-4.
z = sum(g(n)**2 for n in grid)**2
assert 200*H**4 < z < 201*H**4
def total(vec):
    skew = {n:square(vec[n]) for n in grid}
    sums = [0,0]
    for n in grid:
        for k in grid:
            scalar = square(tuple(a[n][j]*g(k) + g(n)*a[k][j] for j in (0,1)))
            for j in (0,1):
                sums[j] += 2*(scalar[j] + skew[n][j]*g(k)**2 + g(n)**2*skew[k][j])
    return tuple(Q(s,S**2*z) for s in sums)

left,right = total(h)
wrong,_ = total(bad)
assert Q(1390636,10**12) < left <= right < Q(1390637,10**12) < Q(1,100000)
assert wrong > Q(12,100)
print("normalized two-sided residual squared in units of 10^-18:",
      floor(10**18*left),ceil(10**18*right))
print("reversing the skew sign in both planes gives > 0.12")
