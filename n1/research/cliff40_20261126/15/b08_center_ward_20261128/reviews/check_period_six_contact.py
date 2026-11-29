"""Direct compact Fourier sum (4) at N=6 including the time-one clover contact."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

from flint import arb, arb_series, ctx


def trace(word):
    # Clifford monomials in Euclidean ordered generators, trace I=4.
    sign, mask = 1, 0
    for index in word:
        if (mask >> (index+1)).bit_count() % 2:
            sign = -sign
        mask ^= 1 << index
    return 0 if mask else 4*sign


def spin_weights():
    planes = list(combinations(range(4), 2))
    data = []
    for sink in ("chi", "T", "S"):
        for projection in ((), (0,)):
            entries = []
            for spin in ((), (0,), (1,), (2,), (3,)):
                row = []
                for i, plane in enumerate(planes):
                    if sink == "T":
                        if plane[0] != 0:
                            continue
                        word = (plane[1],)
                    else:
                        word = plane if sink == "chi" else plane+(0,)
                    for j, source in enumerate(planes):
                        value = -trace(projection+word+spin+source)
                        if value:
                            row.append((i, j, value))
                entries.append(row)
            data.append(entries)
    return data


def circle(numerator, denominator):
    angle = arb(numerator)/denominator
    return angle.cos_pi(), angle.sin_pi()


def curvature(period, labels, separation, omit_contact):
    planes = list(combinations(range(4), 2))
    real = [[arb(0) for _ in planes] for _ in planes]
    imag = [[arb(0) for _ in planes] for _ in planes]
    if not any(labels):
        for i in range(6):
            real[i][i] = arb(1)/period
    for j0 in range(period):
        if not (j0 or any(labels)):
            continue
        modes = (j0, *labels)
        trig = [circle(j, period) for j in modes]
        half = [entry[0] for entry in trig]
        hat = [2*entry[1] for entry in trig]
        curl = [[half[i]*half[j]*(hat[i]*(mu == j)-hat[j]*(mu == i))
                 for mu in range(4)] for i,j in planes]
        scale = 3/(period*sum(h*h for h in hat))
        cosine, sine = circle(2*j0*separation, period)
        for i, left in enumerate(curl):
            for j, right in enumerate(curl):
                gram = scale*sum(x*y for x,y in zip(left, right))
                real[i][j] += cosine*gram
                imag[i][j] += sine*gram
    if omit_contact and separation == 1:
        for index, label in enumerate(labels):
            half_cosine, _ = circle(label, period)
            real[index][index] -= 3*half_cosine**2/4
    return real, imag


def modes(period, omit_contact=False):
    data = []
    weights = spin_weights()
    for labels in combinations_with_replacement(range(period//2+1), 3):
        mult = 6 // prod(factorial(v) for v in Counter(labels).values())
        mult *= 2**sum(j != 0 and 2*j != period for j in labels)
        spatial = [circle(2*j, period) for j in labels]
        w = sum(1-c for c,_ in spatial)
        sine = [s for _,s in spatial]
        spin_weights_by_time = []
        for separation in (period//3-1,period//3,period//3+1):
            real, imag = curvature(period, labels, separation, omit_contact)
            spin_weights_by_time.append([
                [sum(v*(real[i][j] if a < 2 else -imag[i][j]) for i,j,v in entry)
                 for a,entry in enumerate(row)] for row in weights])
        data.append((mult, w, sine, spin_weights_by_time))
    assert sum(row[0] for row in data) == period**3
    return data


def ward(period, data, mass):
    times = (period//3-1,period//3,period//3+1)
    rows = [[0 for _ in range(6)] for _ in times]
    for mult, w, spatial, tensors in data:
        for j0 in range(period):
            c, s = circle(2*j0+1, period)
            wilson = mass+w+1-c
            denom = period**4*(wilson**2+s**2+sum(h*h for h in spatial))
            for a,t in enumerate(times):
                ct, st = circle(t*(2*j0+1), period)
                spin = [ct*wilson,st*s,*[ct*h for h in spatial]]
                for j,row in enumerate(tensors[a]):
                    rows[a][j] += mult*sum(v*p for v,p in zip(row,spin))/denom
    c1,c2 = rows[1][:2]
    tau1,tau2,s1,s2 = [(v-u)/2 for v,u in zip(rows[2][2:],rows[0][2:])]
    denominator = c1*tau2-c2*tau1
    numerator = s2*tau1-s1*tau2
    return numerator/denominator,denominator


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so every interval inequality is checked.")
    ctx.prec = 128
    cap = arb(1)/2592
    mass = arb_series([(-cap).union(cap), 1], prec=2)
    result, determinant = ward(6, modes(6), mass)
    assert 152 < 100*result[0] < 156
    assert 384 < 100*result[1] < 401
    assert -431 < 10**6*determinant[0] < -427
    print("N=6, full cap: -431 < 10^6 delta < -427, 152 < 100 m_W < 156, "
          "384 < 100 dm_W/dm < 401")
    _, omitted = ward(6, modes(6, omit_contact=True), mass)
    assert omitted[0] > 0
    print("N=6 control: deleting the electric time-one contact makes delta positive")
    result, determinant = ward(9, modes(9), -cap)
    assert 26357147 < 10**8*result < 26357148 and determinant > 0
    print("N=9 Fourier cross-check: 26357147 < 10^8 m_W(-1/2592) < 26357148")
