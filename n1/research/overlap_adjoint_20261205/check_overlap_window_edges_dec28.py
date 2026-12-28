"""Replay finite algebra behind the spectral windows on the common schedule.

Issue 305, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Run OPENBLAS_NUM_THREADS=1 python3 -I -B -W error check_overlap_window_edges_dec28.py.
These checks do not prove scale estimates or convergence.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import combinations, product
from pathlib import Path
import re

import numpy as np


ROOT = Path(__file__).resolve().parent
rng = np.random.default_rng(30528144)
stats = Counter()
observed = Counter()
DIM = 8
EYE = np.eye(DIM)
SPIN = np.kron(np.eye(DIM//2), [[0., 1.], [-1., 0.]])
CHI = np.repeat([1., -1.], DIM//2)
CI = SPIN*CHI
BRA = 15


def check(group, passed):
    if not passed:
        raise AssertionError((group, dict(stats)))
    stats[group] += 1


def close(group, left, right):
    check(group, np.allclose(left, right, rtol=2.e-9, atol=2.e-10))


def dependencies():
    for stem in "interval probe measured edges contacts diagonal physical".split():
        text = (ROOT/f"overlap_window_{stem}_dec28.md").read_text()
        refs = re.findall(r"\]\(([^)]+\.md)\),?\s+(?:blob\s+)?\*\*([a-f0-9]{40})\*\*", text)
        check("adjacent pins", len(refs) >= 8)
        for filename, expected in refs:
            data = (ROOT/filename).read_bytes()
            actual = hashlib.sha1(b"blob %d\0" % len(data)+data).hexdigest()
            check("dependency blob", actual == expected)


def random_rows(n):
    return (rng.normal(size=(n, DIM))+1j*rng.normal(size=(n, DIM)))/4


def symplectic():
    q = random_rows(4)[:, :4].copy()
    q[1::2, ::2] = -q[::2, 1::2].conj()
    q[1::2, 1::2] = q[::2, ::2].conj()
    u, _, vh = np.linalg.svd(q)
    return u@vh


def pfaffian(m):
    # Schur elimination with symmetric swaps. Used for the full
    # bordered matrix, without calling an inverse of the sea.
    if m.shape[0] % 2:
        return 0j
    m = m.copy()
    result = 1+0j
    while len(m):
        j = 1+np.argmax(abs(m[0, 1:]))
        if abs(m[0, j]) < 1.e-12:
            return 0j
        if j != 1:
            m[[1, j]] = m[[j, 1]]
            m[:, [1, j]] = m[:, [j, 1]]
            result *= -1
        z = m[0, 1]
        result *= z
        a, b = m[0, 2:], m[1, 2:]
        m = m[2:, 2:] + (np.outer(b, a)-np.outer(a, b))/z
    return result


@lru_cache(None)
def indices(bits):
    return tuple(i for i in range(bits.bit_length()) if bits >> i & 1)


def join_sign(bits, rest):
    inv = sum((rest % (1 << i)).bit_count() for i in indices(bits))
    return (-1)**inv


def exponential(form, base):
    # Each nilpotent two-form factor occurs once. base has one entry
    # per monomial in its original order, including the empty entry.
    out = base.copy()
    for i, j in combinations(range(len(form)), 2):
        mask = (1 << i)+(1 << j)
        for word in range(len(out)):
            if not word & mask:
                out[word | mask] += form[i, j]*join_sign(mask, word)*out[word]
    return out


def fock():
    source = np.zeros((DIM, 1 << DIM), int)
    signs = np.zeros_like(source, dtype=float)
    for i, bits in product(range(DIM), range(1 << DIM)):
        plus = CHI[i] == 1
        j = (i ^ 1) if plus else i
        if (bits >> j & 1) == plus:
            source[i, bits] = bits ^ (1 << j)
            parity = (bits % (1 << j)).bit_count() + (i % 2 if plus else 0)
            signs[i, bits] = (-1)**parity
    return source, signs


SOURCE, SIGNS = fock()


def occupied(frame):
    ket = np.zeros(1 << DIM, complex)
    for rows in combinations(range(DIM), frame.shape[1]):
        ket[sum(1 << i for i in rows)] = np.linalg.det(frame[list(rows)])
    return ket


def apply(row, ket):
    return row@(SIGNS*ket[SOURCE])


def word(ket, rows):
    for row in reversed(rows):
        ket = apply(row, ket)
    return ket[BRA]


def centered(ket, rows):
    # Independently obtain every ordered coefficient using CAR.
    kets = [ket]
    for bits in range(1, 1 << len(rows)):
        i = indices(bits)[0]
        kets.append(apply(rows[i], kets[bits ^ (1 << i)]))
    return np.array([v[BRA] for v in kets])


def paired_blocks(cosines, chosen):
    # Each principal two-line plane carries 0, 1 or 2 occupied pairs.
    z = np.zeros((4, 4))
    basis = np.block([[symplectic(), z], [z, symplectic()]])
    close("spin intertwining", SPIN@basis.conj(), basis@SPIN)
    c = np.diag(np.repeat(cosines, 2))
    s = np.sqrt(np.eye(4)-c*c)
    frame = (basis@np.block([[c, -s], [s, c]]))[:, np.repeat(chosen, 2)]
    proj = frame@frame.conj().T
    d = np.vstack((proj[:4], (EYE-proj)[4:]))
    check("skew sea", np.linalg.norm(CI@d+(CI@d).T) < 1.e-11)
    zero = np.linalg.norm(d@basis, axis=0) < 1.e-11
    check("paired kernel", np.all(zero[::2] == zero[1::2]))
    kernel = basis[:, zero]
    rank = tuple(int(sum(side)) for side in (zero[:4], zero[4:]))
    eig, vec = np.linalg.eigh(d.conj().T@d)
    proj0 = kernel@kernel.conj().T
    zero_basis = vec[:, eig < 1.e-10]
    close("kernel projector", zero_basis@zero_basis.conj().T, proj0)
    k = np.linalg.pinv(d, rcond=1.e-11)-(EYE-proj0)
    blocks = []
    weight = 1.
    for ids in np.split(np.arange(DIM), np.flatnonzero(np.diff(eig) > 1.e-9)+1):
        if eig[ids[0]] < 1.e-10:
            continue
        height = np.sqrt(eig[ids[0]])
        p = vec[:, ids]@vec[:, ids].conj().T
        weight *= height**(len(ids)//2)
        blocks.append((height, p))
        if len(ids) > 4 and height < .999:
            observed["degenerate mixed spaces"] += 1
    return occupied(frame), d, k, blocks, kernel, (-1)**(rank[1]//2)*weight, rank


def compulsory(rows, kernel, factor):
    value = np.zeros(1 << len(rows), complex)
    for ids in combinations(range(len(rows)), kernel.shape[1]):
        bits = sum(1 << i for i in ids)
        value[bits] = factor*np.linalg.det(rows[list(ids)]@kernel)
    return value


def birth_pair(columns):
    # Two independent birth generations. Each generation is
    # common to all the eligible widths on both slots.
    step = np.array([1., 3.])
    depth = np.arange(len(columns)) % 3
    q = np.zeros((len(columns), len(columns)), complex)
    for j, weight in enumerate(step):
        birth = np.sqrt(weight)*columns*(depth[:, None] > j)
        q += birth@CI@birth.T
    h = 3**depth
    close("shared birth", q, (np.minimum.outer(h, h)-1)*(columns@CI@columns.T)/2)
    return q


def complete_reading(ket, b, probes):
    blocks = [*probes, *b]
    value = 0j
    for bits in range(1 << len(b)):
        rows, sign = [], 1
        for i in [*range(len(probes)), *(len(probes)+j for j in indices(bits))]:
            v, chir = blocks[i]
            sign *= chir
            rows.extend((v, v.conj()@SPIN))
        value += sign*word(ket, rows)
    check("positive complete reading", value.real >= -1.e-9 and abs(value.imag) < 1.e-9)
    return value.real


def complete_square(data):
    ket, _, _, _, _, _, rank = data
    b = [(f*(CHI == chir), chir) for f, chir in zip(random_rows(2), [1, -1])]
    rest = [r for v, chir in b for r in [v, v.conj()@SPIN]]
    empty = complete_reading(ket, b, [])

    def norm_sq(prefix):
        full = centered(ket, [*prefix, *rest])
        return np.linalg.norm(full[(1 << len(prefix))-1::1 << len(prefix)])**2

    close("unmarked line square", norm_sq([]), empty**2)
    for sign in [1, -1]:
        f = (random_rows(1)[0]*(CHI == sign), sign)
        pf = complete_reading(ket, b, [f])
        ends = [f[0], f[0].conj()@SPIN]
        close("one odd insertion", sum(norm_sq([row]) for row in ends), 2*pf*empty)
        bound = np.sqrt(max(2*pf*empty, 0.))
        a = .013
        sums = np.zeros(2)
        total = 0.
        for i in range(0, DIM, 2):
            e = (EYE[i], CHI[i])
            pe = complete_reading(ket, b, [e])
            joint = complete_reading(ket, b, [f, e])
            pairs = np.array([[norm_sq([row, y]) for y in EYE[i:i+2]] for row in ends])
            close("complementary assignments", pairs.sum(), 2*pf*pe+2*empty*joint)
            total += pairs[0].sum()
            sums += [pe, joint]
            if sum(rank) and joint > 1.e-7:
                observed["joint sum on kernel"] += 1
        bound += np.sqrt(max(2*pf*a*sums[0], 0.))+np.sqrt(max(2*empty*a*sums[1], 0.))
        check("single-draw square root", np.sqrt(norm_sq([f[0]]))+np.sqrt(a*total) <= bound+1.e-7)


def endpoint(data):
    ket, _, k, blocks, _, _, rank = data
    l = random_rows(8)
    # Include empty, odd and even remaining lists. h is general.
    for m in [0, 1, 2, 4, 6]:
        f, h = random_rows(2)
        rest = list(l[:m])
        left = 0.
        upper = 0.
        for height, p in blocks:
            a = p@k@CI
            close("whole-space skew", a, -a.T)
            w = word(ket, rest+[f, h@p])
            main = word(ket, rest)*(f@a@h)
            rhs = main+sum((-1)**j*(v@a@h)*word(ket, rest[:j]+rest[j+1:]+[f])
                           for j, v in enumerate(rest))
            close("last projected argument", w, rhs)
            left += abs(w)
            upper += abs(f@a@h)*min(1., height/.63)
            if sum(rank) and abs(main) > 1.e-7:
                observed["positive height beside saturated word"] += 1
        check("orthogonal last argument", left <= 1.e-9+np.linalg.norm(h)*np.linalg.norm(
            [word(ket, rest+[f, i]) for i in EYE]))
        check("weighted height bound", upper <= np.linalg.norm(f)*np.linalg.norm(h)/.63+1.e-9)


def masks(rows, k, blocks, raw_contacts, sharp):
    cut = np.zeros((len(rows), len(rows)), complex)
    low = np.zeros_like(cut)
    # Arbitrary phases above the threshold, tied and independent sharp cuts.
    for c, p in blocks:
        ordinary = rows@p@k@CI@rows.T
        if raw_contacts:
            ordinary += rows@p@CI@rows.T
        thresholds = rng.choice([.2, .7, .91, c], size=cut.shape)
        if sharp:
            weights = (c >= thresholds).astype(float)
        else:
            weights = np.exp(1j*rng.uniform(size=cut.shape))*np.minimum(1., c/thresholds)
        weights = np.triu(weights, 1)
        weights += weights.T.copy()
        cut += weights*ordinary
        low += (1-weights)*ordinary
    return cut, low


def check_contacts(data, repeated):
    ket, d, k, blocks, kernel, factor, rank = data
    n = 8
    equations = [1, 4]
    measured = [0, 3, 6]
    output = [2, 5, 7]
    r = random_rows(n)
    if repeated:
        r[7] = r[2]
    eq = np.zeros_like(r)
    eq[equations] = r[equations]
    r[equations] = 0.
    birth = np.zeros((n, n), complex)
    birth[np.ix_(measured, measured)] = birth_pair(r[measured])
    mixed = eq@CI@r.T
    fixed = birth+mixed-mixed.T
    fine = r@CI@r.T
    raw = exponential(fixed+fine, centered(ket, r))
    kernel_base = compulsory(r, kernel, factor)
    direct = exponential(fixed+fine+r@k@CI@r.T, kernel_base)
    close("compulsory factor and all contacts", direct, raw)
    original = r+eq@d
    corr = birth-eq@d@CI@eq.T
    for bits in range(1 << n):
        if bits.bit_count() % 2:
            continue
        ids = list(indices(bits))
        rows = original[ids]
        augmented = np.block([[corr[np.ix_(ids, ids)], rows], [-rows.T, -CI@d]])
        v = pfaffian(augmented)
        close("bordered original", v, raw[bits])
        if sum(rank) and abs(v) > 1.e-7 and set(ids).intersection(equations):
            observed["incident contact on kernel"] += 1
    # Deleting a whole incident equation and ordinary block is allowed.
    for raw_filter, sharp, centered_output in product([False, True], repeat=3):
        if raw_filter and centered_output:
            continue
        q = fixed.copy()
        g = fine.copy()
        if centered_output:
            q[equations[0], output] = 0.
            q[output, equations[0]] = 0.
            g[output] = 0.
            g[:, output] = 0.
        uncut = exponential(q+g, centered(ket, r))
        high, low = masks(r, k, blocks, raw_filter, sharp)
        if raw_filter:
            g = r@kernel@kernel.conj().T@CI@r.T
        result = exponential(-high, uncut)
        close("independent low exponential", result, exponential(q+g+low, kernel_base))
        close("restore high", exponential(high, result), uncut)
        # Separate Pfaffian sum on all sublists, independent of the
        # exponential algorithm. Only the remaining coefficient is uncut.
        top = (1 << n)-1
        terms = Counter()
        for bits in range(1 << n):
            if bits.bit_count() % 2:
                continue
            ids = indices(bits)
            removed = pfaffian(-high[np.ix_(ids, ids)])
            term = removed*join_sign(bits, top ^ bits)*uncut[top ^ bits]
            terms[bits.bit_count()//2] += term
        close("ordered low complements", sum(terms.values()), result[top])
        for count, value in terms.items():
            if count and abs(value) > 1.e-8:
                observed[f"{count} high pairs"] += 1
        if repeated:
            close("uncut repeated rows", uncut[top], 0.)
            if abs(result[top]) > 1.e-8:
                observed["labeled repeated rows"] += 1


def joint_sharp(data):
    ket, d, k, blocks, kernel, _, _ = data
    r = random_rows(8)
    ci = r@CI@r.T
    raw = exponential(ci, centered(ket, r))
    sea = -CI@d
    p0 = kernel@kernel.conj().T
    # Use all positive heights themselves for the threshold. Both
    # conventions must agree with an actual product of projected rows.
    for b, _ in blocks:
        for closed in [False, True]:
            p = p0.copy()
            for c, pc in blocks:
                if c < b or (c == b and closed):
                    p += pc
            high = r@(EYE-p)@(k+EYE)@CI@r.T
            result = exponential(-high, raw)
            low = r@p
            full = np.block([[np.zeros_like(ci), low], [-low.T, sea]])
            close("raw sharp projected borderline", result[-1], pfaffian(full))
            close("same sharp all coefficients", result, exponential(low@CI@low.T, centered(ket, low)))
            # Expand by number of high factors without taking a phase
            # average over any one degenerate space.
            sums = Counter()
            for bits in range(0, 1 << len(r)):
                if bits.bit_count() % 2:
                    continue
                chosen = indices(bits)
                rest = 255 ^ bits
                val = pfaffian(high[np.ix_(chosen, chosen)])*result[rest]*join_sign(bits, rest)
                sums[len(chosen)//2] += val
            close("recombine by high degree", sum(sums.values()), raw[-1])
            for count, val in sums.items():
                if abs(val) > 1.e-8:
                    observed[f"common sharp degree {count}"] += 1


def powers():
    # Check the bookkeeping for every nonempty subset of two odd and
    # one even mark. A scalar must carry total charge zero mod four.
    letters = [1, 1, 2]
    for mask in range(1, 8):
        slots = sum(letters[i] for i in indices(mask))
        power = Fraction(3*slots, 5)
        check("odd or even growth", power >= Fraction(3 if slots % 2 else 6, 5))
        check("scalar charge", (slots % 4 == 0) == (mask == 7))
        for part in range(1, mask):
            if part & mask != part:
                continue
            rest = mask ^ part
            def degree(x):
                return 2*x.bit_count()-1
            check("nonlinear spare power", degree(part)+degree(rest)+1 == degree(mask))
    check("summed scalar power", 4-Fraction(12, 5) == Fraction(8, 5))
    check("near path power", 2-Fraction(6, 5)-Fraction(4, 20) == Fraction(3, 5))
    # Use the residue of the original depths. The selected levels need
    # not have that same residue in the changing-schedule numbering.
    base, previous = 17, 0
    for j in range(1, 28):
        step = 2**j
        start = previous+j
        min_depth = 10**j+start
        original = base+step*(min_depth-previous)
        keep = min_depth+(j % 7)
        cutoff = base+step*(keep-previous)
        check("candidate congruence", cutoff % step == base % step and cutoff >= original)
        residue = (cutoff+step) % (2*step)
        end = cutoff+step*(2*10**(j+2)+1)
        check("next subresidue", end % (2*step) == residue and end > 3*cutoff)
        previous += (end-base)//step
        base = end


def main():
    dependencies()
    powers()
    for cs in [[.43, .78], [.59, .59], [0., .74], [0., 1.]]:
        for chosen in product([False, True], repeat=4):
            state = paired_blocks(cs, chosen)
            complete_square(state)
            endpoint(state)
            joint_sharp(state)
            check_contacts(state, repeated=False)
            if sum(chosen) == 2:
                check_contacts(state, repeated=True)
    for event in ["degenerate mixed spaces", "joint sum on kernel", "incident contact on kernel",
                  "positive height beside saturated word", "1 high pairs", "2 high pairs",
                  "labeled repeated rows", "common sharp degree 4"]:
        check("nonvacuous examples", observed[event] > 0)
    for label, count in sorted(stats.items()):
        print(f"{label}  {count}")
    for label, count in sorted(observed.items()):
        print(f"witness  {label}  {count}")
    print(f"PASS  {sum(stats.values())} checks in {len(stats)} groups")


if __name__ == "__main__":
    main()
