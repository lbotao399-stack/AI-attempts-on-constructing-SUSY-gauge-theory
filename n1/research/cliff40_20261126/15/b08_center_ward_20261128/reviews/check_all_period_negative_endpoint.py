"""Certified negative lower Ward endpoint on the finite bridge. Requires python-flint."""
from fractions import Fraction
from itertools import combinations_with_replacement
from flint import arb, ctx


def signed_totals(period):
    mass = -arb(1)/2592
    t = period//3
    b = 1+mass
    temporal = (b**(period-t-1)+b**(t-1))/(2*(1+b**period))
    magnetic_total = 6*(b-1/b)*temporal/period**4
    electric_total = 2*magnetic_total
    highest = min(54, period//2)
    cosine = [(arb(2*j)/period).cos_pi() for j in range(highest+1)]
    defect = [1-x for x in cosine]
    half = [(1+x)/2 for x in cosine]
    sine2 = [d*(2-d) for d in defect]
    signs = [1 if j == 0 or 2*j == period else 2 for j in range(highest+1)]
    included_count = 1
    for i,j,k in combinations_with_replacement(range(highest+1), 3):
        if k == 0:
            continue
        perm = 1 if i==k else (3 if i==j or j==k else 6)
        mult = perm*signs[i]*signs[j]*signs[k]
        included_count += mult
        di,dj,dk = defect[i],defect[j],defect[k]
        w = di+dj+dk
        b = 1+w+mass
        twice_b_scalar = w*w+di*di+dj*dj+dk*dk+2*mass*(1+w)+mass**2
        sb = (w*(2+w)).sqrt()
        cb = 1+w
        gap = ((w+mass)**2+sine2[i]+sine2[j]+sine2[k])/(2*b)
        sf = (gap*(2+gap)).sqrt()
        cf = 1+gap
        near_b = 1/(cb+sb)**t
        near_f = 1/(cf+sf)**t
        minus_b, plus_b = near_b*(1-near_b), near_b*(1+near_b)
        minus_f, plus_f = near_f*(1-near_f), near_f*(1+near_f)
        dz = sb*cf*minus_b*minus_f+cb*sf*plus_b*plus_f
        weight = 3*mult/(period**3*b*sb*(1-near_b**3)*(1+near_f**3))
        coefficient = weight*twice_b_scalar*dz/(2*b*sf)
        electric = (w+2)*(half[i]*(dj+dk)+half[j]*(di+dk)+half[k]*(di+dj))
        magnetic = (sine2[i]*(half[j]+half[k])+sine2[j]*(half[i]+half[k])
                    +sine2[k]*(half[i]+half[j]))
        electric_total += electric*coefficient
        magnetic_total += magnetic*coefficient
    assert included_count == sum(signs)**3
    tail = arb(0) if included_count == period**3 else arb(2)**(-56)
    return electric_total+tail, magnetic_total+tail


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so every ball inequality is checked.")
    ctx.prec = 104
    b = 1-arb(1)/2592
    for period in range(42,384,3):
        electric, magnetic = signed_totals(period)
        floor = b**(period//3)/(2**11*period**4)
        assert electric < -floor and magnetic < -floor, period
    assert len(range(42,384,3)) == 114
    # Rational upper bound for cosh(19/100)−1 and the phase-space majorant.
    v = Fraction(19,100)
    assert v**2/(2*(1-v**2/12)) < Fraction(1,54)
    q = Fraction(3,5)
    assert 2016*24*26*q*(1+4*q+q*q)/(1-q)**4+72 < 2**27
    assert 39*399 > 6*2593
    print("114 full spatial-orbit bounds with a one-sided tail, N=42,45,...,381: pass")
    print("Energy, moment and determinant constants for the uniform endpoint margin: pass")


if __name__ == "__main__":
    main()
