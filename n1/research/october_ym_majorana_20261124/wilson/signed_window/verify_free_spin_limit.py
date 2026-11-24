"""Outward-rounded evaluation of the massless seam product with its analytic tail."""
from collections import Counter
from fractions import Fraction
from itertools import product
from mpmath import iv


def main():
    iv.dps = 36
    k = 10
    multiplicities = Counter(x*x+y*y+z*z for x,y,z in
                             product(range(-2*k+1,2*k,2),
                                     range(-2*k,2*k+1,2),range(-2*k,2*k+1,2)))
    def spin_log(u):
        q = iv.exp(-u)
        return 2*iv.ln((1+q)/(1-q))
    partial = iv.mpf(0)
    for square, count in sorted(multiplicities.items()):
        partial += count*spin_log(iv.pi*iv.sqrt(square))
    t = iv.pi/iv.sqrt(3)
    v = iv.exp(-t)
    geom = 2*iv.sqrt(v)*(1+v)**2/(1-v)**3
    tail = 4*iv.exp(-iv.pi*k)*geom/(1-iv.exp(-2*iv.pi))
    one = iv.exp(partial + iv.mpf([0,1])*tail)
    three = one**3
    print("Neutral massless continuum ratio", one, "central SU(2) ratio", three)
    for value, lo, hi in ((one, '1.459661123519','1.459661123520'),(three,'3.109969455631','3.109969455633')):
        assert value > iv.mpf(lo) and value < iv.mpf(hi)

    cutoff = 18
    multiplicities = Counter()
    for a,b,c in product(range(-2*cutoff+1,2*cutoff,2),
                         range(-2*cutoff,2*cutoff+1,2),range(-2*cutoff,2*cutoff+1,2)):
        d=(a*a,b*b,c*c)
        multiplicities[sum(d)] += sum(x*x for x in d)+d[0]*d[1]+d[0]*d[2]+d[1]*d[2]
    correction = iv.mpf(0)
    for square, coefficient in multiplicities.items():
        u=iv.pi*iv.sqrt(square)
        correction += 4*iv.pi**4*coefficient*iv.exp(-u)/(u*(1-iv.exp(-2*u)))
    corr_tail=4*87*iv.exp(-iv.pi*cutoff/2)*geom/(1-iv.exp(-2*iv.pi))
    correction += iv.mpf([0,1])*corr_tail
    assert correction > iv.mpf("21.9301020621") and correction < iv.mpf("21.9301020626")
    print("Leading N^-2 correction to log R", correction)

    def asinh(v):
        return iv.ln(v+iv.sqrt(1+v*v))
    rho = iv.mpf(2591)/2593
    modes = Counter(tuple(sorted(map(abs,(x,y,z)))) for x,y,z in
                    product(range(-15,16,2), range(-16,17,2), range(-16,17,2)))
    small = iv.mpf(0)
    for twice_mode,count in modes.items():
        n = max(6,max(twice_mode))
        ss = sum(iv.sin(iv.pi*l/(2*n))**2 for l in twice_mode)
        small += count*spin_log(2*n*asinh(iv.sqrt(rho*ss/(1+2*ss))))
    alpha = iv.mpf(218)/100
    assert 4*asinh(iv.sqrt(rho/3)) > alpha
    shell_ratio = iv.exp(-alpha)*(iv.mpf(21)/19)**3
    outside = 4*19**3*iv.exp(-8*alpha)/((1-iv.exp(-16*alpha))*(1-shell_ratio))
    assert small < iv.mpf('2.009') and outside < iv.mpf('0.001')
    assert iv.exp(3*(small+outside)) < 420
    for n,lo,hi in ((3,'505.77220','505.77222'),(4,'106','107'),(5,'28','29')):
        total = iv.mpf(0)
        mass = -iv.mpf(1)/2592
        for vec in product(range(n),repeat=3):
            d=[1-iv.cos(iv.pi*(2*v+(i==0))/n) for i,v in enumerate(vec)]
            ss=sum(d)
            pair=sum(d[i]*d[j] for i in range(3) for j in range(i))
            disp=2*asinh(iv.sqrt((mass**2+2*(1+mass)*ss+2*pair)/(4*(1+mass+ss))))
            total += spin_log(n*disp)
        bound=iv.exp(3*total)
        assert bound > iv.mpf(lo) and bound < iv.mpf(hi)
    print("PASS outward-rounded exact maximum at N=3, all N>=6 below 420")

    pp = [Fraction(1),Fraction(-1,2),Fraction(-1,2)]
    ap = [Fraction(1,2),Fraction(-1),Fraction(1,2)]
    for m in (Fraction(-1,2592),Fraction(0),Fraction(1,2592),Fraction(2)):
        pweights = []
        for kspace in product(ap,pp,pp):
            b=1+m+sum(1-c for c in kspace)
            u=b*b+1+sum(1-c*c for c in kspace)
            # Probability 1/2 on each of the two r-phase orbits 0 and π, at fixed
            # other toron phases. This exact algebra includes both charged colors.
            def det(cosines):
                out=Fraction(1)
                for c in cosines:
                    out *= u-2*b*c
                return out
            pweights.append((det(pp),det(ap)))
        pdet=adet=Fraction(1)
        for pv,av in pweights:
            pdet *= pv
            adet *= av
        assert (adet*(adet**2+pdet**2))/(pdet*(pdet**2+adet**2)) == adet/pdet


if __name__ == '__main__':
    main()
