"""Exact local Taylor fixture for the positive logarithm, through grade two.

Use epsilon as the formal weak scale, beta=lambda/epsilon**2 and
Var Z=rho*C tensor I_3 with lambda*rho=1 (bilinear continuation).
The three fine logs a_i are the positive links of one SU(2) face
exp(a0) exp(a1) exp(-a2) with fourth link fixed. In the -i Pauli
basis its Wilson term 1-Re(face) has jets |l.a|^2/2 and S3=-det(a),
l=(1,1,-1). Add |a-A b|^2/2 so A=I+l l^t, C=A^-1, a_lin=b.
Use the nonzero affine shift nu=tau*C grad S3(b) and c=b+Z. Then
R3(c,b)=S3(c)+(c-b).A nu. In a first-order occupied vertex use
W1=D((c-b)_0+2(c-b)_2/3), where D(v)=epsilon_ijk v_i p_j h_k
in six anticommuting variables ordered p then h. Choose W2 with
the stationary matching W2(b,b)=-dW1 a2, a2=-C grad S3(b), and
the unit metric compensation +u_f|l.b|^2/2 with u_f=2m.

Compare a direct exponential/logarithm evaluated by a heat operator
with explicit singleton and overlapping-pair sums evaluated by Wick
recursion. Two artificial tags split the same coefficient into
different labels. The shared Gaussian and common tag law are retained.
Also check the corrected four-loop clover on a local double-wrap
lift and reset signs on a Fourier fixture with unit metric.
Only the plaquette and clover use physical local stencils. The other
jets, tags and metric are tests of the identities in A/mixed (2)-(5),
A/components (4), A/generated (2), A/reset sections 2-3. No fitted
Wilson history, global odd flat field or uniform estimate is inferred.
"""

import json
from functools import cache
from itertools import product

from sympy.polys.domains import QQ
from sympy.polys.rings import ring


R, lam, rho, u, v, w, *z = ring("lam rho u v w " + " ".join(f"z{i}" for i in range(9)), QQ)
one, zero, half = R.one, R.zero, QQ(1, 2)
edges = range(3)
ell = (1, 1, -1)
A = [[int(i == j)+ell[i]*ell[j] for j in edges] for i in edges]
C = [[int(i == j)-ell[i]*ell[j]*QQ(1, 4) for j in edges] for i in edges]
assert all(sum(A[i][k]*C[k][j] for k in edges) == int(i == j) for i, j in product(edges, repeat=2))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mat(m, x):
    return [[dot(row, col) for col in zip(*x)] for row in m]


def normal(f):
    # Laurent relation lambda*rho=1, keeping the positive powers visible.
    out = R.zero
    for (a, b, *rest), c in f.items():
        key = (max(a-b, 0), max(b-a, 0), *rest)
        out[key] = out.get(key, QQ.zero)+c
    out.strip_zero()
    return out


def at_center(f):
    return R.from_dict({key: x for key, x in f.items() if not any(key[5:])})


def heat(f):
    """Independent direct evaluation exp(rho*Delta_C/2) at zero."""
    out = at_center(f)
    for k in range(1, 4):
        lap = sum(C[i][j]*f.diff(z[3*i+a]).diff(z[3*j+a])
                  for i, j, a in product(edges, repeat=3))
        f = rho*lap/(2*k)
        out += at_center(f)
    assert all(not any(key[5:]) for key in f)
    return normal(out)


@cache
def moment(ids):
    if not ids:
        return one
    if len(ids) % 2:
        return zero
    i, *rest = ids
    return rho*sum((C[i//3][j//3]*moment(tuple(rest[:k]+rest[k+1:]))
                    for k, j in enumerate(rest) if i % 3 == j % 3), zero)


def wick(f):
    out = R.zero
    for key, x in f.items():
        ids = tuple(i for i, n in enumerate(key[5:]) for _ in range(n))
        out += R.from_dict({key[:5]+(0,)*9: x})*moment(ids)
    return normal(out)


# Exterior masks use the order p0,p1,p2,h0,h1,h2.
def apply(fn, a):
    return {k: x for k, v0 in a.items() if (x := fn(v0))}


def scale(c, a):
    return apply(lambda x: c*x, a)


def add(*args):
    out = {}
    for a in args:
        for k, x in a.items():
            out[k] = out.get(k, zero)+x
    return apply(normal, out)


def wedge(a, b):
    out = {}
    for i, x in a.items():
        for j, y in b.items():
            if i & j:
                continue
            swaps = sum((j & ((1 << k)-1)).bit_count() for k in range(6) if i & (1 << k))
            out[i | j] = out.get(i | j, zero)+(-1)**swaps*x*y
    return apply(normal, out)


def adj(x):
    out = {}
    for i in edges:
        j, k = (i+1) % 3, (i+2) % 3
        out[(1 << j) | (8 << k)] = x[i]
        out[(1 << k) | (8 << j)] = -x[i]
    return apply(normal, out)


def read(a):
    return adj([a[0][i]+QQ(2, 3)*a[2][i] for i in edges])


def direct_log(first, second):
    a = apply(heat, first)
    b = apply(heat, add(second, scale(half, wedge(first, first))))
    return a, add(b, scale(-half, wedge(a, a)))


def cubic(a):
    return -sum(a[0][i]*(a[1][(i+1)%3]*a[2][(i+2)%3]-a[1][(i+2)%3]*a[2][(i+1)%3])
                for i in edges)


def action_jets(a):
    # Quaternion scalar/vector multiplication for the three signed link jets.
    qr, qi = [one, zero, zero, zero], [[zero]*3 for _ in range(4)]
    for sign, x in zip(ell, a, strict=True):
        y = [sign*t for t in x]
        for k in (3, 2, 1):
            qr[k] -= dot(qi[k-1], y)
            for i in edges:
                j, h = (i+1)%3, (i+2)%3
                qi[k][i] += qr[k-1]*y[i]+qi[k-1][j]*y[h]-qi[k-1][h]*y[j]
            if k >= 2:
                qr[k] -= half*dot(y, y)*qr[k-2]
                for i in edges:
                    qi[k][i] -= half*dot(y, y)*qi[k-2][i]
            if k == 3:
                for i in edges:
                    qi[k][i] -= dot(y, y)*y[i]/6
    curl = mat([ell], a)[0]
    assert -qr[2] == half*dot(curl, curl) and -qr[3] == cubic(a)


def cumulant():
    b = [[u, zero, zero], [zero, v, zero], [zero, zero, w]]
    c = [[b[i][j]+z[3*i+j] for j in edges] for i in edges]
    action_jets(c)
    grad = [[cubic(c).diff(z[3*i+j]) for j in edges] for i in edges]
    response = mat(C, grad)
    center = [[at_center(x) for x in row] for row in response]
    assert all(wick(x) == at_center(x) for row in grad for x in row)  # color tadpole
    l = add(read(c), scale(-1, read(b)))
    assert not apply(wick, l) and apply(wick, read(c)) == read(b)
    m = QQ(5, 7)
    cb, cc = (mat([ell], a)[0] for a in (b, c))
    uncompensated = half*(dot(cc, cc)-dot(cb, cb))-m*dot(cb, cb)
    compensation = 2*m*half*dot(cb, cb)
    scalar = uncompensated+compensation
    assert at_center(uncompensated-compensation) == -2*m*(u**2+v**2+w**2)
    singlet = {9 << i: dot(c[0], c[1])-dot(b[0], b[1]) for i in edges}
    w2 = add({0: scalar}, singlet, read(response))
    stationary_shift = scale(-1, read(center))
    assert not add(apply(at_center, w2), stationary_shift)
    direct, labels = [], []
    for tau, weight in ((QQ(1, 3), QQ(1, 3)), (QQ(2, 3), QQ(2, 3))):
        nu = [[tau*x for x in row] for row in center]
        correction = dot(z, sum(mat(A, nu), []))
        r3 = cubic(c)+correction
        gauge = {0: -lam*r3}
        # A common second-order term must disappear in the log difference.
        common = {0: -sum(dot(x, x) for x in c)/3
                  -lam*dot([r3.diff(x) for x in z], sum(nu, []))}
        q = add(w2, read(nu))
        a1, a2 = direct_log(add(gauge, l), add(common, q))
        g1, g2 = direct_log(gauge, common)
        assert a1 == g1
        direct.append(scale(weight, add(a2, scale(-1, g2))))
        # Artificial tag shifts cancel after summing the labels on the same mask.
        offset = scale(tau, adj(b[1]))
        ga = {0: -lam*(cubic(c)+tau*cubic(b))}
        pieces = (add(read(c), offset), add(scale(-1, read(b)), scale(-1, offset)),
                  ga, add(gauge, scale(-1, ga)))
        labels.append((weight, pieces, q))
        mixed = apply(wick, wedge(l, gauge))
        assert mixed and add(read(nu), mixed) == stationary_shift
        assert add(apply(wick, q), scale(-1, mixed)) != add(apply(wick, q), mixed)

    def mean(fn):
        return add(*(scale(prob, apply(wick, fn(parts, q))) for prob, parts, q in labels))

    def cov(i, j):
        joint = mean(lambda a, q: wedge(a[i], a[j]))
        return add(joint, scale(-1, wedge(mean(lambda a, q: a[i]), mean(lambda a, q: a[j]))))

    mixed = add(*(cov(i, j) for i in (0, 1) for j in (2, 3)))
    variance = scale(half, add(*(cov(i, j) for i, j in product((0, 1), repeat=2))))
    result = add(mean(lambda a, q: q), mixed, variance)
    assert result == add(*direct)
    assert result[0] == QQ(9, 8)*rho
    assert all(result[9 << i] == -QQ(3, 4)*rho for i in edges)
    assert all(result[k] == -QQ(17, 12)*rho for k in (27, 45, 54))
    assert len(result) == 7
    # Distinct labels can share tags even when their Gaussian parts do not overlap.
    assert cov(1, 2)[12] == -QQ(2, 81)*lam*u*v**2*w
    assert add(cov(0, 2), cov(1, 2), cov(0, 3), cov(1, 3)) == mixed
    assert variance != scale(half, add(cov(0, 1), cov(1, 0)))
    # Replacing the two centered edge marginals by independent copies erases C_02.
    first, last = adj(z[:3]), scale(QQ(2, 3), adj(z[6:]))
    split = scale(half, apply(wick, add(wedge(first, first), wedge(last, last))))[27]
    assert split == -rho*(C[0][0]+QQ(4, 9)*C[2][2])
    assert split-result[27] == rho/3
    return {"grades": [0, len(result)], "legs_0_2_4": [str(result[i]) for i in (0, 9, 27)],
            "lost_overlap_error": str(split-result[27]), "tag_covariance": str(cov(1, 2)[12])}


def clover():
    # At the intersection of two cuts the local shift is chosen to be zero.
    # In the potential A_y=x*B, all four first variations are computed by
    # oriented steps. The lifted center correction precedes the clover sum.
    good = bad = zero
    for dx, dy in product((-1, 1), repeat=2):
        x = y = 0
        sign, variation = 1, zero
        for i, j in ((dx, 0), (0, dy), (-dx, 0), (0, -dy)):
            sign *= (-1)**((x//8)*(((y+j)//8)-(y//8)) % 2)
            variation += x*j*u
            x, y = x+i, y+j
        assert (x, y) == (0, 0) and sign == (-1 if dx == dy == -1 else 1)
        raw = sign*variation
        good += dx*dy*sign*raw/4
        bad += dx*dy*raw/4
    assert good == u and bad == u/2
    # Plane wave at pi/2, scaled by q to remove the common 1/q.
    wave = (0, 1, 0, -1)
    k = QQ(sum((wave[(i+1)%4]-wave[i])**2 for i in range(4)), 4)
    kc = QQ(sum((wave[(i+1)%4]-wave[i-1])**2 for i in range(4)), 16)
    dloc = QQ(5, 7)
    dq = -dloc*(kc-k)/k
    assert k == 1 and kc == half and dq == dloc/2
    assert dloc*(kc-k)+dq*k == 0
    # Check the signed identity even on formal masks violating nesting.
    for old, atom, moved in product((0, 1), repeat=3):
        common = old*atom
        f = v+half*dloc*good**2
        unit = half*w**2
        price = atom*unit+(1-atom)*u
        regular = common*(f-v)-dloc*atom*unit+dq*moved*unit
        forced = -(1-old)*v+(old-common)*(f-v)-dloc*(price-atom*unit)+dq*(price-moved*unit)
        assert -(lam-dloc+dq)*price+v+regular+forced == -lam*price+old*f
        if old == atom == moved == 1:
            assert not forced
    return {"clover": str(good), "uncorrected": str(bad), "dq": str(dq), "masks": 8}


if __name__ == "__main__":
    data = {"cumulant": cumulant(), "reset": clover()}
    print(json.dumps(data, sort_keys=True, separators=(",", ":")))
