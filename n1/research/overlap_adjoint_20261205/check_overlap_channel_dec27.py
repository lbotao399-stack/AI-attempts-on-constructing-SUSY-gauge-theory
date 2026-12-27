#!/usr/bin/env python3
"""Exact finite controls for the five-coordinate transport.

Requires SymPy. The analytic input bounds, selections and limits are in
the written proofs. No estimate at an unbounded depth is tested here.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha1
from itertools import combinations, product
from math import isqrt
from pathlib import Path

from sympy import Matrix, Poly, Rational, diff, expand, eye, symbols, zeros


PINS = {
    "overlap_channel_jets_dec27.md": "f532d69f290cbbb67c71d1d9fc28090c45821dc8",
    "overlap_channel_regular_dec27.md": "6393df347b18e59c4a1f82137f14bf22df8dbb6d",
    "overlap_channel_rough_dec27.md": "b6916fe451b79e9b3055ce184e9b7e9196dbba6a",
    "overlap_channel_step_dec27.md": "328d10ad20e7a524510b4b4fa05ad884f96c83eb",
    "overlap_channel_transport_dec27.md": "02fd3ce9e20f27a6548e8d090100dced22ef2bc2",
    "overlap_joint_schedule_limits_dec26.md": "61cffc261002b5877ff8a6035100c614e8fbff8b",
    "overlap_occupied_components_dec24.md": "78e89b5f5123d3c7a9104642d7f2c4751a5217e4",
    "overlap_occupied_determinant_dec24.md": "99ccc444c8cc938df7160bc6f07061d8c77ef898",
    "overlap_occupied_ends_dec24.md": "3c27ff60b3809220492baf75556549295d15ff1b",
    "overlap_occupied_generated_dec24.md": "a13af93f6505d5b66921d18e16d2f1fcfe3a5bcb",
    "overlap_occupied_mixed_dec24.md": "0acf56e684731b3bb5b6cabfb00e02c4c1bd8326",
    "overlap_occupied_reset_dec24.md": "24c9d1a2838b102f244d857bf10b0a29ab61f043",
    "overlap_occupied_stationary_dec24.md": "be6db9289afcec35ad04616a858153b785a437dd",
    "overlap_occupied_wave_dec24.md": "98e52052436fd601bd05b5449c38bdfced0c89c0",
    "overlap_order_integration_dec26.md": "b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9",
    "overlap_order_kernels_dec26.md": "2defd13a61842e148cf526e84dd05a93ce149c19",
    "overlap_order_marks_dec26.md": "8f15ec7cbb92f9f578b34d0b69d17cec24aed34b",
    "overlap_original_current_matrix_dec27.md": "acf29996bf35b5d5b40bd7b2b3ae0c87598527e7",
    "overlap_regulator_jets_dec27.md": "2e87e557dde4e78770cd8285c1c4b6620f25e8f2",
    "overlap_regulator_step_dec27.md": "5cdfc0906422c190f402475b07b9f321b0151269",
    "overlap_regulator_support_dec27.md": "23f311b25a13055655190bd1f424938a5f5b4290",
    "overlap_regulator_trace_dec27.md": "ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b",
    "overlap_regulator_weights_dec27.md": "56cc8e48f68d61a2cff39613d2a56eb4ef582ecc",
    "overlap_schedule_bands_dec26.md": "74bd292239c35addb62e0774ca61a0914f78a452",
    "overlap_schedule_breaking_dec26.md": "0992360b2935d173f30409d694a615f25f76e188",
    "overlap_schedule_columns_dec26.md": "0af3494e8e99bbc22130965f8848da43fbe0af50",
    "overlap_schedule_common_dec26.md": "c07cdcd69795530093b3566ba10ce8640ca61923",
    "overlap_schedule_field_equations_dec26.md": "674823e519b703f01a1f50f78ac91f3258a65b38",
    "overlap_schedule_limits_dec26.md": "6cb1cb6755310124994ad9b99596bf95b2c66336",
    "overlap_schedule_products_dec26.md": "6e9b4c707fe61b3e652d119cd70eb058fc749b41",
    "overlap_schedule_regulator_parts_dec27.md": "c842152274a6436ce4f478aa7aa5ff5cf396eec9",
    "overlap_schedule_stationary_dec26.md": "2aed01970a66f66d323d33ed362d1e66aabe5280",
    "overlap_schedule_step_dec26.md": "6733e4b85872a5f19ef58c725d7b51242c4d2bd8",
    "overlap_spin_gaussian_dec25.md": "212e71e34a99046ca939b7b14b8947b2d1f4d4d5",
    "overlap_supercurrent_separated_dec25.md": "c7243f773b7215c5e43a3654569860108ad099b8",
    "overlap_variation_graph_dec27.md": "ae47b6bfaefde288240025c3576c762f8f9ab318",
    "overlap_variation_output_dec27.md": "797288575d8246151fb0da4e30a300594f51e840",
    "overlap_window_loop_dec25.md": "adfd5193f2963937adb8c996f1ea587c3362ee59",
    "overlap_window_match_dec25.md": "e3d30da0d8f82675dcd1fe6be16ec830ece9209b",
}


COUNT = Counter()


def check(label, ok):
    if not ok:
        raise AssertionError(label)
    COUNT[label] += 1


def inputs():
    for name, pin in PINS.items():
        data = (Path(__file__).resolve().parent / name).read_bytes()
        check("input blobs", sha1(b"blob %d\0" % len(data) + data).hexdigest() == pin)


def adjustments():
    # Test the sign of the nonzero wave solution, also for complex data.
    from sympy import I
    for a, p, q in product(range(1, 8), range(-3, 4), range(-3, 4)):
        h = a + 1
        f = Rational(a, 19) * (1 + I)
        d = Rational(p, 160) * I
        r = Rational(q, 160)
        z = f / (h*h*(1 - d - r))
        check("spin reading", expand(f + h*h*z*(-1 + d + r)) == 0)
        check("wave absorption", 15*h*h*abs(z) <= 16*abs(f))
        loc, sine = Rational(a, 13), Rational(q, 11)
        cl, old = Rational(1, 27), Rational(p, 17)
        check("reset sign", (old - (loc-sine))*cl == old*cl - loc*cl + sine*cl)
    for i, j in product(range(1, 21), repeat=2):
        e = F(i, 20)
        decay = F(j, 20)
        for size in [F(0), e/2, e]:
            wave = F(1, 8) * decay * size
            new = F(1, 8) * decay * size + wave + e/2
            check("unmarked induction", new <= 3*e/4)


def moments():
    # Exact first tests including arbitrary translations of the polynomial lifts.
    # The five coefficients use two independent directions in each profile
    # and spin test and a further linear curl.
    for m in [3, 5, 7, 9]:
        L = m*m
        for offset, spin_shift, curl_shift in product(range(-2, 3), repeat=3):
            constant = F(0)
            lifted = [m*L**4 * F(1, L**2) * F(1, m**3) *
                      (F(u, L) + delta * constant)
                      for u, delta in zip([1, 3, -5, 2, 7],
                                          [offset, -offset, spin_shift, -spin_shift, curl_shift])]
            check("five principal moments", lifted == [1, 3, -5, 2, 7])
            check("lower moment necessary", m*L**4*F(1, L**2*m**3) == L)
        # Difference of a centered box has a zero of order k at each
        # nonprincipal root. Work in Z[z] to include composite L.
        z = symbols("z")
        box = Poly(sum(z**i for i in range(L)), z)
        for k in [5, 6]:
            f = box**k
            for j in range(4):
                check("alias polynomial", f.diff((z, j)).rem(box).is_zero)
        for r in [1, L-1, L, L+1, 2*L, L*L]:
            if r > L:
                check("three end tail", (1+F(r, L))**3 <= 8*F((1+r)**3, L))
            for k in [2, 3]:
                check("higher curl factors", m*L**4*F(1, m**3*L**(2*k)) == F(1, L**(2*k-3)))
    # Connected link order, including all three profile remainder costs.
    for p, a, b in product(range(3), repeat=3):
        twice = 2*p + (4+2*a) + (3+2*b)
        check("short orders", (twice < 11) == (p+a+b <= 1))


def conditional():
    # Test the conditional ratio of averages with three tags. The first two
    # conditional coefficients are common. The third may vary freely.
    z, v, w, A, B, C = symbols("z v w A B C")
    probs = [Rational(1, 7), Rational(2, 7), Rational(4, 7)]
    for flip, k in product([-1, 1], range(1, 9)):
        weights = [1+z*(k+i*flip)+z**2*(2*k-i) for i in range(3)]
        resp = [v*z+w*z**2+r*z**3 for r in [A, B, C]]
        mean = lambda arr: sum(p*f for p, f in zip(probs, arr))
        cov = expand(mean([a*b for a, b in zip(weights, resp)]) - mean(weights)*mean(resp))
        check("conditional tag ratio", all(cov.coeff(z, j) == 0 for j in range(4)))
        resp[0] += z**2
        diff3 = expand(mean([a*b for a, b in zip(weights, resp)]) - mean(weights)*mean(resp))
        check("tag dependence obstruction", diff3.coeff(z, 3) != 0)
    # Compare formal stationary inversion to the rooted tree expression.
    a, b, u, d = symbols("a b u d")
    for m, c in product([1, -1, 2], [Rational(1, 3), Rational(3, 4)]):
        R = a**3*u + a*b**2 + a**2*b*d + a**4
        G = a+2*b + a**2-d*b*a + b**3
        def jet(expr):
            pol = Poly(expr, b)
            return sum(pol.nth(j)*b**j for j in range(4))
        f = diff(R, a)
        sol = m*b
        for _ in range(3):
            sol = jet(m*b-c*f.subs(a, sol))
        check("stationary residual", jet(sol-m*b+c*f.subs(a, sol)) == 0)
        tree = G-c*diff(G, a)*f+c*c*diff(G, a)*diff(f, a)*f
        check("stationary cubic", jet(G.subs(a, sol)-tree.subs(a, m*b)) == 0)
        check("missing tree path", jet((diff(G, a)*diff(f, a)*f).subs(a, m*b)) != 0)
    for q, k, n in product(range(3), range(6), range(8)):
        if k >= q:
            check("connected truncation", (n-2*(q-k) <= 3) ==
                  ((q == k and n <= 3) or (k == q+1 and n <= 1)))


def norm(mat):
    return max(sum(abs(mat[i, j]) for j in range(mat.cols)) for i in range(mat.rows))


def intervals():
    # A full 8-dimensional test with nonconstant exact columns, feedback
    # from three unread directions and all five simultaneous initial vectors.
    n = 12
    def arr(i, rows, cols, denom):
        return Matrix(rows, cols, lambda k, l:
                      Rational(((k+1)*(l+3)+i*(l+4)+i*i*(k+2)) % 11-5, denom))
    def frame(s):
        return eye(5).col_join(arr(s, 3, 5, 512))
    def ideal(s):
        return frame(s) + zeros(5).col_join(arr(2*s+1, 3, 5, 2048))
    def unread(s):
        return arr(s+2, 5, 3, 1024).col_join(arr(s+3, 3, 3, 1024))
    M = [eye(5)+arr(s, 5, 5, 65536) for s in range(n)]
    check("noncommuting", M[0]*M[1] != M[1]*M[0])
    T = []
    for s in range(n):
        mat = (frame(s)*M[s] - unread(s)*frame(s+1)[5:, :]).row_join(unread(s))
        T.append(mat)
        check("moving frame intertwining", T[s]*frame(s+1) == frame(s)*M[s])
        check("local comparison", norm(T[s]*ideal(s+1)-ideal(s)) <= Rational(1, 64))
    def ordered(items, l, r):
        out = eye(items[0].rows)
        for k in range(l, r):
            out = out*items[k]
        return out
    for t in range(n+1):
        diffmat = frame(t)-ideal(t)
        zs = {}
        budget = 0
        delta = zeros(5)
        for s in reversed(range(t)):
            local = T[s]*ideal(s+1)-ideal(s)
            rem = T[s]*diffmat + local
            zs[s] = rem[:5, :]
            prev = diffmat
            diffmat = rem-frame(s)*zs[s]
            delta = M[s]*delta+zs[s]
            budget += norm(zs[s])
            P = ordered(M, s, t)
            check("zero readings", diffmat[:5, :] == zeros(5))
            check("all feedback increments", norm(diffmat)+norm(zs[s]) <=
                  norm(prev)/8 + 4*norm(local))
            check("accumulated reading", delta == P-eye(5))
            check("residual column", frame(s)*delta+diffmat ==
                  ordered(T, s, t)*frame(t)-ideal(s))
            check("variation of constants",
                  sum((ordered(M, s, k)*zs[k] for k in range(s, t)), zeros(5)) == delta)
            check("sum budget", budget <= Rational(1, 8))
            check("ordered segment bounds", norm(P)<=Rational(8, 7)
                  and norm(P-eye(5))<=Rational(1, 7) and norm(P.inv())<=Rational(7, 6))
    # Check both endpoint weights telescope in the original order.
    for i, t in combinations(range(n+1), 2):
        ratios = [3**(2*(1+k % 2)) for k in range(n)]
        h = [2**(j//3) for j in range(n+1)]
        t0 = [Rational(1, 4+j) for j in range(n+1)]
        raw = [M[k]*h[k]*t0[k]/(3**(1+k%2)*h[k+1]*t0[k+1]) for k in range(n)]
        net = 1
        for k in range(i, t):
            net *= ratios[k]
        check("telescoping weights", ordered(raw, i, t)*isqrt(net)*h[t]*t0[t] ==
              ordered(M, i, t)*h[i]*t0[i])


def partitions():
    for size in range(1, 8):
        for costs in product([1, 4, 7, 8], repeat=size):
            intervals = []
            for k in costs:
                if not intervals or intervals[-1]+k > 16:
                    intervals.append(0)
                intervals[-1] += k
            check("greedy partition", all(8 <= z <= 16 for z in intervals[:-1]) and
                  intervals[-1] <= 16 and len(intervals) <= 1 + F(sum(costs), 8))
    # Check the signed failure indicators in the original order.
    for n in range(1, 11):
        for mask in product([0, 1], repeat=n):
            terms = [int(f and not any(mask[:i])) for i, f in enumerate(mask)]
            check("first failed face", sum(terms) == int(any(mask)))
            new = int(not any(mask))
            old = int(not any(mask[:n//2]))
            check("indicator on enlarged support", new + (old-new) == old and
                  (old == new or sum(terms) == 1))


def contacts():
    # Source signs from moving incident labels against preceding spectators.
    for n in range(5):
        for ps in product([0, 1], repeat=n):
            for idx in product([0, 1], repeat=n):
                move = sum(ps[i]*ps[k] for i in range(n) for k in range(i)
                           if idx[i] and not idx[k])
                order = [i for i in range(n) if idx[i] and ps[i]]
                order.extend(i for i in range(n) if not idx[i] and ps[i])
                inv = sum(1 for i, j in combinations(order, 2) if i > j)
                check("graded sublists", (-1)**move == (-1)**inv)
    for d in range(1, 7):
        gauge = Matrix([1, -2, 2, 3, 4+d])
        raw = Matrix([d, -d, d*d, 3-d, -1])
        fail = Matrix([3-d, 2*d+1, -4, -3, 2])/d**3
        def eliminate(g):
            e = g[-1]/gauge[-1]
            h = g-e*gauge
            return Matrix([e, h[2]-h[0], h[3]-h[1]])
        check("gauge identity", eliminate(gauge) == Matrix([1, 0, 0]))
        check("single completion", eliminate(raw)-eliminate(fail) == eliminate(raw-fail))
        check("coefficient on failed gauge", eliminate(gauge-fail)[0] == 1-eliminate(fail)[0])
        for profile in product(range(-2, 3), repeat=3):
            measure = Matrix([profile, profile[::-1], (d, 0, -d)])
            for sign in [-1, 1]:
                full = sign * measure*eliminate(raw)
                kept = sign * measure*eliminate(raw-fail)
                rough = sign * measure*eliminate(fail)
                check("full vector measure", full-kept == rough and
                      abs(norm(full)-norm(kept)) <= norm(rough))
    # If log log x >= 4, the interval count is absorbed in exp((log log x)^2/2).
    for k in range(4, 257):
        check("logarithmic count", F(k*k, 4) >= k)
        # x = exp(exp(k)); exp(k) > 2 k^2 follows at large k from its cubic.
        if k >= 13:
            check("spacing comparison", F(k**3, 6) > 2*k*k)


if __name__ == "__main__":
    for test in [inputs, adjustments, moments, conditional, intervals, partitions, contacts]:
        test()
    for name, count in sorted(COUNT.items()):
        print(f"{name}: {count}")
    print(f"PASS {sum(COUNT.values())} exact finite checks in {len(COUNT)} groups")
    print("The analytic estimates and continuum conclusions require the written proofs.")
