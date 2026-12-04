"""Enclose compact two-clover readings on the whole inverse-period interval."""
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from check_finite_thermal_negative_ward import iv, rational_enclosure


def hull(lo, hi):
    return iv.mpf([lo.a, hi.b])


def scaled_energy(squared, h):
    # E/h = 2 asinh(h sqrt(squared)/2)/h, including h=0.
    value = iv.sqrt(squared)
    return value * hull(1 - (h*value)**2/24, iv.mpf(1))


def tail():
    total = iv.mpf(0)
    for shell, decay in ((25, iv.mpf(9)/5), (64, iv.mpf(1))):
        ratio = (iv.mpf(shell+1)/shell)**4 * iv.exp(-decay)
        assert ratio < 1
        total += 500000000 * shell**4 * iv.exp(-decay*shell)/(1-ratio)
    return hull(-total, total)


def readings(h):
    one = iv.mpf(1)
    third = one/3
    # Write floor(N/32)/N = 1/32 - epsilon, with 0 <= epsilon <= h.
    displacement = one/32
    clocks = (third, third-h, third-displacement-h+hull(0*h,h),
              third+displacement-h-hull(0*h,h))
    log_linear = -32-512*h
    rho = hull(log_linear-32**3*h**2/(3*(1-32*h)), log_linear)
    scale = iv.exp(32*third)
    zero_link = 1-32*h
    norms = []
    for r in clocks:
        v = [scale*iv.exp(rho*length)/(zero_link*(1+iv.exp(rho))) for length in (r, 1-r)]
        norms.append([2*v[i]+v[1-i] for i in range(2)])
    # [(1-32h)-(1-32h)^(-1)]/(2h), with the removable zero filled.
    zero_slope = (-32+512*h)/zero_link
    mixed = [sign*zero_slope*2*scale*iv.exp(rho*length)/(zero_link*(1+iv.exp(rho)))
             for sign, length in ((1,third),(-1,1-third))]
    spatial = []
    for j in range(25):
        angle = iv.pi*j
        sinc = hull(1-(angle*h)**2/6, one)
        spatial.append(2*(angle*sinc)**2)
    for modes in combinations_with_replacement(range(25), 3):
        if modes == (0,0,0):
            continue
        count = factorial(3) // prod(factorial(modes.count(j)) for j in set(modes))
        count *= 2**sum(j != 0 for j in modes)
        y = [spatial[j] for j in modes]  # (1-cos k_i)/h^2
        w = sum(y)
        shift = -32+h*w
        link = 1+h*shift
        offset = (shift**2+sum(v*(2-h*h*v) for v in y))/(2*link)
        sf = iv.sqrt(offset*(2+h*h*offset))
        sg = iv.sqrt(w*(2+h*h*w))
        cf, cg = 1+h*h*offset, 1+h*h*w
        fermion = scaled_energy(2*offset, h)
        photon = scaled_energy(2*w, h)
        spin = (shift-h*offset)/sf
        c = [1-h*h*v/2 for v in y]
        electric = (1+h*h*w/2)*sum(c[i]*2*sum(y[j] for j in range(3) if i != j)
                                    for i in range(3))
        magnetic = sum(c[i]*c[j]*2*(y[i]+y[j]) for i,j in combinations(range(3),2))
        cross = magnetic*sg/sf
        pole = count*scale/(4*link*sg*(1+iv.exp(-fermion))*(1-iv.exp(-photon)))
        for f,g in product((1,-1), repeat=2):
            weights = [pole*iv.exp(-fermion*(r if f==1 else 1-r)-photon*(r if g==1 else 1-r))
                       for r in clocks]
            slope = -(f*sf*cg+g*sg*cf)
            for i,sign in enumerate((1,-1)):
                ee = electric*(1-f*sign*spin)
                full = ee+magnetic*(1+f*sign*spin)+2*f*g*cross
                for row,weight in zip(norms,weights,strict=True):
                    row[i] += weight*full
                mixed[i] += weights[0]*slope*(ee+f*g*cross)
    error = tail()
    return [[v+error for v in row] for row in norms], [v+error for v in mixed]


def verify(h):
    (central, middle, early, late), (forward, reverse) = readings(h)
    assert forward < 0 and reverse < 0 and min(central+middle+early+late) > 0
    ratios = (-reverse/forward, middle[1]/middle[0], early[0]/middle[0], late[1]/middle[1])
    assert -7*ratios[0] < ratios[1] and ratios[0] < 0
    assert ratios[1] < 1 and ratios[2] < iv.mpf(19)/5 and ratios[3] < iv.mpf(271)/1000
    return [rational_enclosure(r,10**6) for r in ratios]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    iv.dps = 35
    boxes = [verify(iv.mpf([i,i+1])/(8*82944)) for i in range(8)]
    print('10^6 times a/b, middle spin ratio, forward early ratio, reverse late ratio',
          [(min(x for x,y in group),max(y for x,y in group)) for group in zip(*boxes,strict=True)])
    u,v = iv.log(iv.mpf(1000)/271),iv.log(iv.mpf(19)/5)
    assert u < iv.mpf(4)/3 and 4*(7*u-v) > iv.mpf(31217)/1000
    assert iv.mpf(31217)/1000-iv.mpf(154)/(3*2592) > 31
