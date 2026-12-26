"""#908, finite exact identities and a separate eight-site Bloch diagnostic."""
from itertools import combinations
from pathlib import Path
from runpy import run_path

import sympy as s

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

donor = run_path(str(Path(__file__).resolve().parents[1] / "check_quartet.py"))
I, K, g, T, L = (donor[k] for k in ("I", "K", "lab_gamma", "T", "L"))
planes = list(combinations(range(4), 2))
tri = list(combinations(range(1, 4), 2))


def exact():
    c, d = s.symbols("c d", real=True)
    e = s.eye(4)
    X = -c*e + I*d*g[0]
    Y = (e+X)/2
    # D_0 psi' = (1-X) M sin(qx)/4, positive frequency.
    assert ((Y*(-I*(1+c)*g[0]) - d*(e-X)/2).applyfunc(
        lambda a: s.simplify(s.expand(a).subs(d*d, 1-c*c)))) == s.zeros(4)
    assert s.expand(d*d-(1-c)*(1+c)).subs(d*d, 1-c*c) == 0
    assert T[1]*T[2]-T[2]*T[1] == T[0]
    for n in [1, 2]:
        sn = [s.sin(s.pi*n*x/4) for x in range(8)]
        cs = [s.cos(s.pi*n*x/4) for x in range(8)]
        assert sum(a*a for a in sn) == sum(a*a for a in cs) == 4
        assert all(s.simplify((sn[(x+1)%8]-sn[x-1])/2-sn[1]*cs[x]) == 0
                   for x in range(8))
        if n == 1:
            save = (sn, cs)
        else:
            for u in save:
                for v in (sn, cs):
                    assert sum(x*y for x, y in zip(u, v)) == 0
    for parity in (0, 2):
        cols = []
        for i, j in tri:
            for k in (0, 1):
                v = s.eye(4)[:, parity+k]
                for cq in (0, s.sqrt(2)/2):
                    block = [s.zeros(4, 1) for _ in planes]
                    block[planes.index((i, j))] = v/2
                    block[planes.index((0, i))] = (1+cq)*g[0]*g[j]*v/4
                    block[planes.index((0, j))] = -(1+cq)*g[0]*g[i]*v/4
                    cols.append(s.Matrix.vstack(*(b[parity:parity+2, :] for b in block)))
        mat = s.Matrix.hstack(*cols)
        assert mat.rank() == 12
        assert mat.det(method="domain-ge").expand().simplify() == -s.Rational(1,524288)
        print("raw image rank", parity, mat.rank(), "det", mat.det(method="domain-ge").expand().simplify())
    # Both labels at one end are odd. A local even correction always moves as a pair.
    xx, xy, yx, yy, c1, c2, k1, k2 = s.symbols("xx xy yx yy c1 c2 k1 k2")
    bare = -xx*yy+xy*yx
    # k1,k2 denote the two cross choices with a single local replacement.
    both = s.Symbol("both")
    mix1, mix2 = k1+c2*both, k2+c1*both
    ren = bare+c1*k1+c2*k2+c1*c2*both
    assert s.expand(ren-c1*mix1-c2*mix2+c1*c2*both-bare) == 0
    a, b, c, d = s.symbols("a b c d", real=True)
    assert s.expand((a+c)**2+(b+d)**2-(a*a+b*b+c*c+d*d)) == 2*a*c+2*b*d
    print("exact polar derivative, two harmonics, charge replacement and interference OK")


def numeric():
    import numpy as np
    from scipy.linalg import expm
    from scipy.optimize import root

    def mat(x):
        return np.array(x.tolist(), dtype=complex)

    gs, ts, ls = ([mat(x) for x in v] for v in (g, T, L))
    frame, basis = mat(donor["frame"]).real, mat(donor["basis"])
    tau = np.arange(8)
    cb = np.vstack([np.eye(12)]*8)/np.sqrt(8)
    ch = np.kron(np.eye(8), np.diag([1]*6+[-1]*6))
    inv = np.kron(np.eye(8)[(-tau)%8], np.eye(12))
    spin = np.kron(np.eye(8), np.kron(mat(donor["spin_j"]), np.eye(3)))
    unit = np.eye(96)
    bd, ed = .125, .04

    def operator(h, t, rz, sign=1):
        r, z = rz
        seed = frame@np.array([[0,0,-r],[bd+ed,0,0],[0,bd-ed,0],[0,0,z]])
        pot = np.tile(t*seed, (8, 1, 1))
        pot[:, 1, 1] += h*np.sin(np.pi*tau/2)
        pot[:, 2, 2] += h*np.sin(np.pi*tau/2)
        xx = 3*unit.astype(complex)
        links = np.empty((8,4,2,2), complex)
        for m in range(4):
            for i in tau:
                tr = expm(1j*sum(x*y for x, y in zip(pot[i,m], ls)))
                links[i,m] = expm(-sum(x*y for x, y in zip(pot[i,m], ts)))
                j = (i+(m == 0))%8
                up = np.s_[12*i:12*i+12]
                down = np.s_[12*j:12*j+12]
                u = np.exp(1j*sign*t)*tr
                xx[up, down] -= np.kron(np.eye(4)-gs[m], u)/2
                xx[down, up] -= np.kron(np.eye(4)+gs[m], u.conj().T)/2
        lam, v = np.linalg.eigh(xx.conj().T@xx)
        assert np.min(lam) > .5
        D = (unit+xx@(v/np.sqrt(lam))@v.conj().T)/2
        return D, xx, links

    def reduce_low(D):
        ev, v = np.linalg.eigh(D.conj().T@D)
        assert ev[12] > .06
        w = v[:,:12]@(v[:,:12].conj().T@cb)
        lam, z = np.linalg.eigh(w.conj().T@w)
        assert min(lam) > .99
        return w@(z/np.sqrt(lam))@z.conj().T

    def clover(links):
        out = np.empty((8,6,3), complex)
        for x in tau:
            for k, (i,j) in enumerate(planes):
                steps = [(i,1),(j,1),(i,-1),(j,-1)]
                val = np.zeros((2,2), complex)
                for r in range(4):
                    loop = np.eye(2)
                    y = x
                    for m, sg in steps[r:]+steps[:r]:
                        z = (y+sg*(m == 0))%8
                        loop = loop@(links[y,m] if sg == 1 else links[z,m].conj().T)
                        y = z
                    assert y == x
                    val += (loop-loop.conj().T)/8
                out[x,k] = [-2*np.trace(M@val) for M in ts]
        assert np.max(abs(out.imag)) < 1e-14
        return out.real

    def avg(f, P):
        return np.einsum("xpc,xscj->psj", f, P.reshape(8,4,3,-1))/np.sqrt(8)

    ref = np.zeros((6,4,12), complex)
    for m, a in [((1,2), np.eye(4)/2), ((0,1), gs[0]@gs[2]/4),
                 ((0,2), -gs[0]@gs[1]/4)]:
        ref[planes.index(m),:,::3] = a
    for h in [.01, .005, .0025]:
        D, _, links = operator(h, 0., (2., 0.))
        assert np.linalg.norm(inv@D@inv-ch@D@ch) < 1e-12
        W = reduce_low(D)
        assert np.linalg.norm(D@W) < 1e-12
        err = np.max(np.abs(avg(clover(links), W)/h**2-ref))
        print("periodic fiber", h, "12 zeros, normalized error", "%.3g"%err)
        assert err < .8*h
    h = .001
    for n in (3*2**17, 3*2**18):
        t = np.pi/n
        def tune(rz, final=False):
            D, X, links = operator(h,t,rz)
            V = reduce_low(D)
            Q = V.conj().T@((D-D.conj().T)/(1j*t))@V
            A = basis.conj().T@Q[6:,:6]@basis
            z = A[0,0]-A[0,1:]@np.linalg.solve(A[1:,1:], A[1:,0])
            if not final:
                return [z.real,z.imag]
            return D, X, V, links, A
        rz = root(tune, [2.00159, 0.], tol=1e-9, options={"eps":1e-12}).x
        assert np.linalg.norm(tune(rz)) < 2e-8
        D, X, V, links, A = tune(rz, True)
        Dm = operator(h,t,rz,-1)[0]
        assert np.linalg.norm(Dm@spin-spin@D.conjugate()) < 1e-12
        ev, v = np.linalg.eigh(ch@X)
        assert np.linalg.norm(D-(unit+ch@(v*np.sign(ev))@v.conj().T)/2)<1e-12
        U, sv, Wt = np.linalg.svd(A)
        assert sv[-2] > .01
        P = np.column_stack((V[:,:6]@basis@Wt.conj().T[:,-1],
                             V[:,6:]@basis@U[:,-1]))
        assert np.linalg.norm(D@P)<1e-11
        proj = np.linalg.norm(avg(clover(links),P)[planes.index((1,2))],axis=0)/h**2
        assert min(proj) > .3
        # Lift the two selected columns in this fiber. Test the actual centered residue.
        rz[0] += 1e-5
        D, _, V, links, A = tune(rz, True)
        U, _, Wt = np.linalg.svd(A)
        P = np.column_stack((V[:,:6]@basis@Wt.conj().T[:,-1],
                             V[:,6:]@basis@U[:,-1]))
        small = P.conj().T@D@P
        c = np.linalg.norm(small[:,0])
        assert 1e-6 < c/t < 1e-5
        Z = avg(clover(links),P)[planes.index((1,2))]/h**2
        res = c*np.linalg.norm((Z@(np.linalg.inv(small)-np.eye(2))@Z.conj().T)[:2,2:])
        assert .08 < res < .17
        print("four-sign p and -p", n, "r,z", rz-[1e-5,0], "raw overlap", proj,
              "c/t", "%.6g"%(c/t), "c scaled cross", "%.6g"%res)


if __name__ == "__main__":
    exact()
    numeric()
