"""Check winding parity costs and the two Majorana divisions at a singular seam."""
from itertools import combinations, combinations_with_replacement, product

from sympy import Matrix, Rational, Symbol, cancel, diag, eye, expand, zeros
from check_signed_temporal_decay import pfaffian


def check_flows():
    cases = 0
    for period in range(3, 8):
        for slots in (2, 4, 6):
            pairs = slots // 2
            for times in combinations_with_replacement(range(period), slots):
                if times[0] != 0:
                    continue
                gaps = [right-left for left, right in zip(times, times[1:]+(period,))]
                for rows in combinations(range(slots), pairs):
                    counts = [0] * period
                    for i, time in enumerate(times):
                        counts[time] += 1 if i in rows else -1
                    cumulative = []
                    flow = 0
                    for charge in counts:
                        flow += charge
                        cumulative.append(flow)
                    assert flow == 0
                    for k in range(-pairs-3, pairs+4):
                        slopes = [(k > s) - (k < s) for s in cumulative]
                        potential = [0]
                        for slope in slopes:
                            potential.append(potential[-1] + slope)
                        cost = sum(abs(k-s) for s in cumulative)
                        assert cost == k * potential[-1] + sum(
                            b*f for b, f in zip(counts, potential[:-1]))
                        parity_cost = sum(gaps[k % 2::2])
                        assert sum((k-s) % 2 for s in cumulative) == parity_cost
                        assert cost >= parity_cost + period * max(0, abs(k)-pairs-1)
                        cases += 1
    return cases


def check_fugacity():
    w = Symbol('w', nonzero=True)
    z = Symbol('z', real=True)
    shift = Matrix([[0, 0, 0, w], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]])
    # This polynomial mimics the two real Majorana spin closures. A defect
    # on site zero makes only the periodic closure singular at z=1.
    bare = 3*eye(4)-shift-shift.inv()
    price = 1/bare.subs(w, 1).inv()[0, 0]
    block = bare-diag(z*price, 0, 0, 0)
    charge = Matrix.vstack(Matrix.hstack(zeros(4), eye(4)),
                           Matrix.hstack(-eye(4), zeros(4)))
    dirac = diag(block, block.subs(w, 1/w).T)
    at_seams = {}
    for sign in (1, -1):
        skew = charge*dirac.subs(w, sign)
        sea = pfaffian(skew)
        # Mark coordinate 1 at the source and its conjugate at time 2.
        marked = cancel(sea * skew.inv()[1, 6])
        assert marked.is_polynomial(z)
        at_seams[sign] = sea, marked
    f_p, p_p = at_seams[1]
    f_a, p_a = at_seams[-1]
    assert f_p.subs(z, 1) == 0 and f_a.subs(z, 1) != 0 and p_p.subs(z, 1) != 0
    # The skew contraction uses one Dirac border and the fixed charge conversion.
    border = cancel(dirac.det()*(dirac.inv()*charge.inv())[1, 6])
    for sign, (sea, marked) in at_seams.items():
        assert cancel(border.subs(w, sign)-sea*marked) == 0
    even = cancel((border+border.subs(w, -w))/2)
    odd = cancel((border-border.subs(w, -w))/2)
    assert expand((f_p+f_a)*(f_p-f_a)-(f_p**2-f_a**2)) == 0
    for sign, projected in ((1, even), (-1, odd)):
        assert cancel((f_p+f_a)*(p_p+sign*p_a)
                      -4*projected.subs(w, 1)+(f_p-f_a)*(p_p-sign*p_a)) == 0
    for slopes in product((-1, 0, 1), repeat=4):
        potential = [0]
        for step in slopes:
            potential.append(potential[-1]+step)
        cut = shift.subs(w, Rational(2)**potential[-1])
        gauge = diag(*(Rational(2)**value for value in potential[:-1]))
        distributed = gauge*cut*gauge.inv()
        for t, step in enumerate(slopes):
            assert distributed[(t+1) % 4, t] == Rational(2)**step


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable certificate assertions")
    count = check_flows()
    check_fugacity()
    print(f"{count} winding borders, 81 distributed twists and both singular-seam identities passed.")
