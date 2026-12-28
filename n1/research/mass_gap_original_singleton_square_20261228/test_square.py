"""Direct finite checks of the ordered square and phase, Python 3.11+ and NumPy.

The first suite uses rational arithmetic and an independent CAR action
with a paired occupied ket. The second uses non-real overlapping rows.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import runpy

import numpy as np


HERE = Path(__file__).resolve().parent
support = runpy.run_path(str(HERE.parent/"mass_gap_original_paired_occupation_20261228/test_occupation.py"))
word, frozen, pencil = (support[k] for k in ("word", "frozen", "pencil"))
counts = Counter()


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    counts[name] += 1


def close(name, value, correct):
    error = np.max(np.abs(value-correct))
    if not error <= 3e-11 * max(1., np.max(np.abs(correct))):
        raise AssertionError((name, error))
    counts[name] += 1


def acted(i, create, ket):
    out = [0] * 16
    for mask, value in enumerate(ket):
        if value and bool(mask & (1 << i)) != create:
            s = (-1)**((mask % (1 << i)).bit_count())
            out[mask ^ (1 << i)] = s*value
    return tuple(out)


def direct_car(p, j):
    # Paired columns u, -J bar(u). Use p_ii as the common squared norm.
    rank = np.trace(p)
    v = [0]*16
    if rank == 0:
        v[0] = 1
    elif rank == 4:
        v[-1] = 1
    else:
        check("filled rank", rank == 2)
        i = next(k for k in range(4) if p[k, k])
        u = p[:, i]
        w = -j @ u
        for a, b in combinations(range(4), 2):
            v[(1 << a) | (1 << b)] = (u[a]*w[b]-w[a]*u[b])/p[i, i]
    check("ket norm", sum(x*x for x in v) == 1)
    return tuple(v)


def car_suite():
    for eye, j, g, c, d in support["rational_inputs"]():
        a = frozen(pencil(c, d, 0*eye))
        form = frozen(c@d)
        p = (eye+g@(2*d-eye))*support["Q"](1, 2)
        v = direct_car(p, j)

        @lru_cache(maxsize=None)
        def apply(indices, centered):
            if not indices:
                return v
            i, tail = indices[0], indices[1:]
            ket = apply(tail, centered)
            x = acted(i, False, ket) if i >= 2 or not centered else (0,)*16
            y = acted(i ^ 1, True, ket) if i < 2 or not centered else (0,)*16
            return tuple(s+(-1)**i*t for s, t in zip(x, y, strict=True))

        bases = [tuple(row) for row in eye]
        norms = 0
        for k in range(5):
            for indices in product(range(4), repeat=k):
                b = tuple(bases[i] for i in indices)
                # The 4-slot Pf(C) and Pf(-C) are both -1 here.
                centered = word(a, tuple(row*2 for row in b))
                raw = -word(form, b)
                source_phase = (-1)**(k//2)
                check("centered CAR", source_phase*centered == apply(indices, True)[3])
                check("raw CAR", source_phase*raw == apply(indices, False)[3])
                if all(x < y for x, y in zip(indices, indices[1:])):
                    norms += centered**2
        check("coordinate norm", norms == 1)
        # Both matching and mismatching isolated lines, including
        # simultaneous zero modes of opposite chirality.
        phase = sum((-1)**len(selection) * (-1)**sum(selection) *
                    word(a, tuple(bases[t]*2 for h in selection for t in (2*h, 2*h+1)))
                    for selection in support["selections"]([0, 1]))
        check("source phase", phase == 1)
        if word(a, ()) == 0:
            check("singular normalized", norms == 1 and phase == 1)
        apply.cache_clear()


def complex_suite():
    eye = np.eye(4, dtype=complex)
    g, j, c = (support["support"][key] for key in ("G5", "SPIN_J", "C"))
    plus, minus = (eye+g)/2, (eye-g)/2
    rng = np.random.default_rng(837)
    for trial in range(8):
        if trial < 4:
            p = (0*eye, eye, minus, plus)[trial]
        else:
            u = rng.normal(size=4)+1j*rng.normal(size=4)
            u /= np.linalg.norm(u)
            col = np.column_stack([u, -j@u.conj()])
            p = col @ col.conj().T
        d = plus @ p + minus @ (eye-p)
        a = frozen(pencil(c, d, 0*eye))
        close("complex form", c@d, -(c@d).T)

        def value(b):
            return word(a, tuple(tuple(f)*2 for f in b))

        def mate(f):
            return f.conj()@j

        def prob(l):
            coeff = (-1)**sum(sig == 1 for sig, _ in l)
            return coeff*value([y for _, f in l for y in (f, mate(f))])

        rows = []
        for sig in (1, 1, -1, -1):
            f = (rng.normal(size=4)+1j*rng.normal(size=4))*(1+sig*g.diagonal())/3
            rows.append((sig, f))
        for lab in list(support["selections"](rows)) + [[rows[0]]*2, [rows[0], rows[2]]*2]:
            left, right, rotated = 0, 0, 0
            for choices in product((0, 1), repeat=len(lab)):
                z = list(zip(lab, choices, strict=True))
                b = [mate(f) if take else f for (_, f), take in z]
                val = value(b)
                close("conjugate", value([mate(f) for f in b]), np.conj(val))
                close("reversal", value(b[::-1]), (-1)**(len(b)*(len(b)-1)//2)*val)
                left += abs(val)**2
                pair_left = [item for item, bit in z if not bit]
                pair_right = [item for item, bit in z if bit]
                pl, pr = prob(pair_left), prob(pair_right)
                for q in (pl, pr):
                    check("complex sign", abs(np.imag(q)) < 3e-11 and np.real(q) >= -3e-11)
                right += pl*pr
                charge = sum(s for s, _ in pair_left)-sum(s for s, _ in pair_right)
                close("phase cancellation", (1j**charge-1)*pl*pr, 0)
                rotated += 1j**charge*pl*pr
            close("rotated response", left, rotated)
            close("square", left, right)
            for gauge in (0., .61, 5.):
                close("pointwise weight", gauge**2*left, gauge**2*right)
            # Four options per label including the empty and doubled choices.
            full = 0
            for assignment in product(range(4), repeat=len(lab)):
                b = []
                for (_, f), state in zip(lab, assignment, strict=True):
                    if state & 1:
                        b.append(f)
                    if state & 2:
                        b.append(mate(f))
                full += abs(value(b))**2
            close("full norm", full, sum(prob(sub) for sub in support["selections"](lab))**2)

        norm = sum(abs(value(sub))**2 for sub in support["selections"](list(eye)))
        close("basis", norm, 1)
        gam = [(1, eye[0]), (-1, eye[2])]
        close("complex phase", sum(prob(sub) for sub in support["selections"](gam)), 1)
        if trial < 3:
            close("complex zero vacuum", value([]), 0)


def audit():
    replay = runpy.run_path(str(HERE/"verify.py"))
    sources = replay["sources"]()
    check("pins", (len(sources), sum(len(p[1]) for p in sources.values())) == (259, 1585))
    try:
        replay["pin"](HERE/"OriginalSquare.lean", "a"*40)
    except ValueError:
        check("wrong pin", True)
    else:
        raise AssertionError("bad source pin accepted")


if __name__ == "__main__":
    audit()
    car_suite()
    complex_suite()
    print(f"PASS {sum(counts.values())} exact and numerical checks in {len(counts)} groups.")
    print(dict(sorted(counts.items())))
