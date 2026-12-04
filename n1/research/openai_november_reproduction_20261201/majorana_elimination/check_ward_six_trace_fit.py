"""Minimize the six original Ward errors on the certified two-field numerator zeros."""
from fractions import Fraction
from itertools import combinations
from math import ceil, floor

from check_heavy_ward_reflection import readings
from check_rhmc_ward_first_batches import mean
from check_ward_ordered_orbits import complete_planes, magnitude
from check_winding_origins import add, determinant, difference, times


def spectator_rows(planes):
    rows = []
    zero = (Fraction(0), Fraction(0))
    for source in (None, 'E', 'B'):
        projected = {key: (entry if source is None or key[-1] == source else zero, zero)
                     for key, entry in planes.items()}
        rows.extend(zip(*readings(projected)[-1], strict=True))
    return rows


def three_row_cost(rows):
    # Signed cofactors of the two columns (mass, mixing), in cyclic order.
    minors = [determinant(rows[i][:2], rows[j][:2]) for i,j in ((1,2),(2,0),(0,1))]
    denominator = (0,0)
    numerator = (0,0)
    for minor,row in zip(minors,rows,strict=True):
        denominator = add(denominator, magnitude(minor))
        numerator = add(numerator, times(minor, row[2]))
    assert denominator[0] > 0
    return times(magnitude(numerator), (1/denominator[1], 1/denominator[0]))


def measure(period, bracket):
    lo,hi = [Fraction(endpoint,100000) for endpoint in bracket]
    fields = []
    for samples,defect in complete_planes(period):
        lift = 2*2*36*105*defect
        field = {}
        for key in samples[0]:
            low,high = mean([s[key] for s in samples])
            field[key] = low-lift,high+lift
        fields.append(spectator_rows(field))
    def mix(first,second):
        boxes = [tuple((1-w)*x+w*y for x,y in zip(first,second,strict=True))
                 for w in (lo,hi)]
        return min(x for x,_ in boxes), max(y for _,y in boxes)
    rows = [[mix(a,b) for a,b in zip(fst,snd,strict=True)]
            for fst,snd in zip(*fields,strict=True)]
    three = three_row_cost([rows[i] for i in (0,3,5)])
    trial = {42: (285998,-4811), 48: (-12720,-281428)}[period]
    mass,mixing = [Fraction(k,10**6) for k in trial]
    # Apply the common trial coefficients before mixing. All readings depend
    # on the same probability, including the three entries of each row.
    def residual(row):
        c,tau,s = row
        return add(s,add(times(c,(mass,mass)),times(tau,(mixing,mixing))))
    residuals = [mix(residual(fst),residual(snd)) for fst,snd in zip(*fields,strict=True)]
    chosen = {42:(0,1,4), 48:(0,2,5)}[period]
    subset = [rows[i] for i in chosen]
    minors = [determinant(subset[i][:2],subset[j][:2]) for i,j in ((1,2),(2,0),(0,1))]
    # Each signed cofactor has constant sign, so their normalized absolute
    # weights are positive and sum to one for every point of the box.
    signs = []
    for minor,i in zip(minors,chosen,strict=True):
        assert minor[0]*minor[1] > 0 and residuals[i][0]*residuals[i][1] > 0
        signs.append(1 if residuals[i][0]>0 else -1)
    assert all(minor[0]*sign > 0 for minor,sign in zip(minors,signs,strict=True)) or all(
        minor[0]*sign < 0 for minor,sign in zip(minors,signs,strict=True))
    adjusted = [[times((sign,sign),entry) for entry in (*rows[i][:2],residuals[i])]
                for sign,i in zip(signs,chosen,strict=True)]
    # Equate the three signed residuals. Strictly positive dual weights make
    # all three equalities necessary at every minimizer of these rows.
    contrasts = [[difference(x,y) for x,y in zip(row,adjusted[2],strict=True)]
                 for row in adjusted[:2]]
    c,tau,offset = zip(*contrasts,strict=True)
    minor = determinant(c,tau)
    assert minor[0]*minor[1] > 0
    reciprocal = (1/minor[1],1/minor[0])
    rhs = [(-hi,-lo) for lo,hi in offset]
    delta_mass = times(determinant(rhs,tau),reciprocal)
    delta_mixing = times(determinant(c,rhs),reciprocal)
    low = min(row[2][0] for row in adjusted)
    high = max(row[2][1] for row in adjusted)
    for i,(mass_col,mixing_col,_) in enumerate(rows):
        if i not in chosen:
            corrected = add(residuals[i],add(times(mass_col,delta_mass),times(mixing_col,delta_mixing)))
            assert magnitude(corrected)[1] < low
    assert 0 < low <= high and three[1] < low
    def outward(interval):
        return floor(interval[0]*10**12),ceil(interval[1]*10**12)
    # At the finite-mixture numerator zero the full-spectator Ward mass is zero.
    # Intersect the six intervals in the single remaining mixing coefficient.
    pair_costs = []
    for fst,snd in combinations(rows,2):
        total = add(magnitude(fst[1]),magnitude(snd[1]))
        assert total[0] > 0
        pair_costs.append(times(magnitude(determinant(fst[1:],snd[1:])),
                                (1/total[1],1/total[0])))
    massless = tuple(map(max,zip(*pair_costs,strict=True)))
    assert massless[0] > high
    def coefficients(center,delta):
        return floor(10**5*(center+delta[0])),ceil(10**5*(center+delta[1]))
    return (outward((low,high)),outward(three),
            coefficients(mass,delta_mass),coefficients(mixing,delta_mixing),outward(massless))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable certificate assertions')
    cases = (
        (42, (18785,18791), ((44461,44803),(35858,37010),(28546,28653),(-750,-212),(150861,151201))),
        (48, (22408,22415), ((100404,100693),(71717,72211),(-1308,-1236),(-28535,-27750),(102553,103002))),
    )
    for period,bracket,expected in cases:
        result = measure(period,bracket)
        assert result == expected
        print(period, 'six, three, fitted mass, mixing, six at zero fitted mass:', *result)
