"""Exact torus replay of the two-dimensional real Wilson mass-root Hessian."""

import sympy as s


def checks():
    nt, nz = 4, 3
    sites = nt * nz
    i = s.I
    gt, gz = s.diag(1, -1), s.Matrix([[0, 1], [1, 0]])
    J = gt * gz
    Dt = s.zeros(2 * sites)
    for axis, gamma in enumerate([gt, gz]):
        U = s.zeros(sites)
        for t in range(nt):
            for z in range(nz):
                target = ((t + 1) % nt, z) if axis == 0 else (t, (z + 1) % nz)
                U[t * nz + z, target[0] * nz + target[1]] = 1
        W, grad = s.eye(sites) - (U + U.T) / 2, (U - U.T) / 2
        Dt += s.kronecker_product(W, s.eye(2)) + s.kronecker_product(grad, gamma)
    big_J = s.kronecker_product(s.eye(sites), J)
    assert (big_J * Dt).T == -big_J * Dt
    assert Dt.rank() == 2 * sites - 2
    L = s.kronecker_product(s.ones(sites, 1), s.eye(2))
    P = (L * L.T) / sites
    inverse_on_complement = (Dt + P).inv(method='DM') - P
    assert (Dt * inverse_on_complement) == s.eye(2 * sites) - P
    F = s.Matrix([b * v for b in [1, -1, 0, 0] for v in [1, -1, 0]])
    G = s.Matrix([b * v for b in [0, 0, 1, -1] for v in [1, -1, 0]])

    def direct(f, g):
        Mf = s.kronecker_product(s.diag(*f), s.eye(2))
        Mg = s.kronecker_product(s.diag(*g), s.eye(2))
        return (L.T * (Mf * inverse_on_complement * Mg + Mg * inverse_on_complement * Mf) * L) / sites

    def fourier(f):
        result = 0
        for k in range(nt):
            for l in range(nz):
                if k == l == 0:
                    continue
                st, sz = 2 * s.pi * k / nt, 2 * s.pi * l / nz
                W = 2 - s.cos(st) - s.cos(sz)
                s2 = s.sin(st) ** 2 + s.sin(sz) ** 2
                hat = sum(f[t*nz+z] * s.expand_complex(s.exp(i*(t*st+z*sz)))
                          for t in range(nt) for z in range(nz)) / sites
                result += (s.conjugate(hat)*hat).simplify() * W / (W**2+s2)
        return s.simplify(2*result)

    w = F + 2*G
    for f in [F, G]:
        q = fourier(f)
        assert q > 0 and direct(f, f) == q * s.eye(2)
        mixed = direct(w, f)
        assert mixed == mixed[0, 0] * s.eye(2) and mixed[0, 0] != 0
        print(f'Joint mean-zero separated probe: two-spin Schur = Fourier '
              f'root second derivative {q}; mixed derivative in w direction {mixed[0,0]}.')

    h, A, B, AF, BF = s.symbols('h A B AF BF')
    fp = -2 * (h - A) * AF - BF
    product = fp.subs(h, A+s.sqrt(B)) * fp.subs(h, A-s.sqrt(B))
    assert s.expand(product) == BF**2 - 4*B*AF**2
    print('Exact two-root product identity BF²−4B AF².')


if __name__ == '__main__':
    checks()
