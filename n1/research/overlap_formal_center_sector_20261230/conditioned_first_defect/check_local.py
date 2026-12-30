"""Two-cut counterexample. Phase, spatial and domination identities only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt


def magnetic(n, L, q):
    # Fundamental angle in units of pi/n^2 (links exp(i angle sigma_3)).
    N = n*L

    def u1(s, u):
        return q*(u % n)*n if s % n == n-1 else 0

    def u2(s, u):
        return -q*(s % n)

    corners = 0
    for s, u in product(range(N), repeat=2):
        curl = u1(s, u)+u2(s+1, u)-u1(s, u+1)-u2(s, u)
        corner = s % n == u % n == n-1
        assert curl == -q + q*n*n*corner
        assert (2*curl) % (2*n*n) == (-2*q) % (2*n*n)
        corners += corner
    assert corners == L*L and q*corners % 2 == q % 2
    # Signed cell characters in pi/L units.
    chars = list(range(1, 2*L, 2))
    assert all(e*L % (2*L) == L for e in chars)
    return N**2


def cuts(N):
    # Each corner with odd cut parity cancels the fourth AP sign
    # exactly on the two charged colors. Third AP is canceled there.
    corners = list(product(range(2), repeat=2))
    hits = []
    for b,c in corners:
        charges = [q for q in (-1, 0, 1)
                   if (1+q) % 2 == (1+(b+c)*q) % 2 == 0]
        hits.append(len(charges))
    assert hits == [0,2,2,0]
    A, B = {0,1}, {N//2, N//2+1}
    tests = 0
    for mask in range(2**N):
        verts = [i for i in range(N) if mask >> i & 1]
        if any(3*min(abs(i-j), N-abs(i-j)) >= N
               for i in verts for j in verts):
            continue
        # Seeing a cut edge requires seeing both endpoints.
        bits = [(b if A <= set(verts) else None,
                 c if B <= set(verts) else None) for b,c in corners]
        assert Counter(bits[1:3]) == Counter(bits[::3])
        tests += 1
    return tests


def tree(mod, size):
    # Abelian counting example for the Haar-tree bound. 3 vertices,
    # 3 links in a cycle, radius set of size 'size', arbitrary center.
    centers = (1, 0, 3)
    counts = Counter()
    for g in product(range(mod), repeat=3):
        for noise in product(range(size), repeat=3):
            counts[tuple((g[j]+centers[j]+noise[j]-g[(j+1) % 3]) % mod
                         for j in range(3))] += 1
    v = F(size,mod)
    for count in counts.values():
        # density w.r.t. uniform fields
        assert F(count, size**3) <= v**(-3+3-1)
    return len(counts)


def check():
    faces = sum(magnetic(n,L,q) for n in (4,8,32,96) for L in (1,3,9)
                for q in (1,2,3,6))
    masks = sum(cuts(N) for N in (8,10,12))
    atoms = sum(tree(mod,size) for mod in range(3,8) for size in (1,2,3))
    print("Magnetic faces",faces,"two-cut masks",masks,"finite tree atoms",atoms)


def check_selection():
    cases = 0
    lo, hi = (F(15,16),F(1)), (F(45,16),F(3))
    small = (F(0),F(1,256))
    # Y in units m. Four possible conditional populations per branch.
    # The illustrative bounded traces are deterministic at each setting.
    for a, b, c, d, e in product(lo,small,small,small,hi):
        mean = (a+b)/2
        u = (2*mean-c-d)/(e-d)
        assert 0 < u < 1
        assert (c+(1-u)*d+u*e)/2 == mean
        difference = (c*c+(1-u)*d*d+u*e*e-a*a-b*b)/2
        assert difference >= lo[0]*(hi[0]-lo[1])/2-hi[0]*max(c,d)
        assert (difference-mean/32)/2 >= F(1,3)
        cases += 1
    assert (F(45,16)-1)*F(15,32)/2 > F(1,3)
    print("Two degree selection tests",cases)


def check_marginals():
    count = 0
    for K in range(2,10):
        for mask in range((1<<K)-1):
            E, O = (Counter(v & mask for v in range(1<<K)
                            if v.bit_count()%2 == bit) for bit in (0,1))
            assert E == O and set(E.values()) == {1 << (K-mask.bit_count()-1)}
            count += 1
    print("Parity marginals",count)


def check_rows():
    cases = 0
    # p=(2k+spin) pi/N. |sin p| >= 2*dist(2k+spin,N Z)/N.
    for N in (32,96,288,864,2592):
        for spin in (0,1):
            count = 0
            for k in range(N):
                u = (2*k+spin) % N
                d = min(u, N-u)
                if 4*d*d <= N:
                    count += 1
            assert count <= 2*(1+isqrt(N))
            assert count**2 <= 8*N
            cases += 1
    print("Two-axis low momentum bounds",cases)


if __name__ == "__main__":
    check()
    check_selection()
    check_marginals()
    check_rows()
