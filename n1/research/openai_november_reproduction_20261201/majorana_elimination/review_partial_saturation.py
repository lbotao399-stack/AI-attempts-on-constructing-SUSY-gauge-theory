"""Independent finite-ring comparison of Dirac and Majorana partial integrals."""
from itertools import combinations

P = 17
D = 8
E = (0, 1, 4, 5)
R = (2, 3, 6, 7)
ROOT = 6
IMAG = 4


def parity(left, right):
    count = 0
    while left:
        bit = left & -left
        count += (right & (bit - 1)).bit_count()
        left -= bit
    return (-1)**count


def wedge(left, right):
    answer = {}
    for a, x in left.items():
        for b, y in right.items():
            if not a & b:
                mask = a | b
                answer[mask] = (answer.get(mask, 0) + x*y*parity(a, b)) % P
    return {mask: value for mask, value in answer.items() if value}


def scale(x, z):
    return {m: v*z % P for m, v in x.items() if v*z % P}


def add(x, y):
    output = dict(x)
    for m, v in y.items():
        output[m] = (output.get(m, 0)+v) % P
    return {m: v for m, v in output.items() if v}


def mult(factors):
    result = {0: 1}
    for f in factors:
        result = wedge(result, f)
    return result


def atom(slot):
    return {1 << slot: 1}


def extract(x, slots):
    mask = sum(1 << j for j in slots)
    # Pull the ordered top to the left.
    top = mult(atom(slot) for slot in slots)[mask]
    return {m ^ mask: v*top*parity(mask, m ^ mask) % P
            for m, v in x.items() if m & mask == mask}


def run():
    assert ROOT**2 % P == 2 and IMAG**2 % P == P-1
    root_inv = pow(ROOT, -1, P)
    # Charge is diag(J,J,-J,-J), Pf(C_E)=-1. In both coordinate lists
    # put the four surviving xi at the same slots, 8..11.
    charge = [[0]*D for _ in range(D)]
    for j, sign in enumerate([1,1,-1,-1]):
        charge[2*j][2*j+1] = sign
        charge[2*j+1][2*j] = -sign
    psi = [{} for _ in range(D)]
    bar = [{} for _ in range(D)]
    xi = [{} for _ in range(D)]
    for j, idx in enumerate(E):
        psi[idx], bar[idx], xi[idx] = atom(2*j), atom(2*j+1), atom(j)
    for j, idx in enumerate(R):
        xi[idx] = atom(8+j)
        psi[idx] = scale(xi[idx],root_inv)
    for idx in R:
        partner = idx ^ 1
        bar[idx] = scale(xi[partner], root_inv*charge[partner][idx])
    xi_donor = list(xi)
    eta = []
    for idx in E:
        b = scale(bar[idx ^ 1], charge[idx][idx ^ 1])
        xi_donor[idx] = scale(add(psi[idx], b), root_inv)
        eta.append(scale(add(psi[idx], scale(b, -1)), pow(IMAG*ROOT, -1, P)))
    # Verify all 2^(2d) donor basis elements, suppressing the sqrt(2)
    # factors, and record each output row's support at the patch restriction.
    rows = {}
    for donor in range(1 << (2*D)):
        slots = []
        for j in range(D):
            if donor >> (2*j) & 1:
                slots.append(j)
            if donor >> (2*j+1) & 1:
                slots.append(j ^ 1)
        if len(set(slots)) != len(slots) or not set(E).issubset(slots):
            continue
        key = tuple(j for j in R if j in slots)
        rows[key] = rows.get(key,0)+1
    assert len(rows) == 2**len(R)
    assert all(n == 2**(len(E)+len(key)) for key,n in rows.items())
    print('graded row sizes', [rows[R[:q]] for q in range(5)])
    reduced = []
    for singular in (False, True):
        k = [[0]*D for _ in range(D)]
        for i, j in combinations(range(D), 2):
            v = 3*i*j + 4*i + 5*j + 2
            if i in E and j in E:
                # Rank two as j-i. Perturb its (0,1) entry for the nonsingular case.
                v = j-i + int(not singular and (i,j)==(0,1))
            k[i][j], k[j][i] = v, -v
        dirac = [[-sum(charge[i][s]*k[s][j] for s in range(D))
                  for j in range(D)] for i in range(D)]
        donor = mult(add({0:1}, scale(wedge(psi[j], bar[i]),dirac[i][j]))
                     for i in range(D) for j in range(D))
        physical = mult(add({0:1},scale(wedge(xi[i],xi[j]),-k[i][j]))
                        for i,j in combinations(range(D),2))
        (_, _, e, f) = E
        pf = (k[0][1]*k[e][f]-k[0][e]*k[1][f]+k[0][f]*k[1][e]) % P
        assert (pf==0) == singular
        count = 0
        for marked in ((), (0,), (0,1), (2,), (0,2,3), E):
            marked_donor = wedge(donor,mult(xi_donor[j] for j in marked))
            marked_physical = wedge(physical,mult(xi[j] for j in marked))
            target = extract(marked_physical,range(4))
            ordinary = extract(marked_donor,range(8))
            saturated = extract(wedge(marked_donor,mult(eta)),range(8))
            assert ordinary == scale(target,pf) and saturated == target
            count += len(target)
        reduced.append((pf,count))
    print('eliminated Pfaffian and nonzero marked coefficients', reduced)
    # Regroup two C-stable patches interleaved in a permuted frame with odd shuffle.
    first, second = (0,1,2,4), (3,5,6,7)
    top = mult(atom(j) for j in range(8))
    assert extract(extract(top, first), second) == {0:P-1}
    assert extract(extract(top, second), first) == {0:P-1}
    assert extract(top, range(8)) == {0:1}
    print('odd ambient shuffle checked in both orders')


if __name__ == '__main__':
    run()
