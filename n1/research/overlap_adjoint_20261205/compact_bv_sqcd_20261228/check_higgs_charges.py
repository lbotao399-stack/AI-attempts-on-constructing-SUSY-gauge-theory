"""Ward matrices, source contacts, Proca and massive spin checks."""
from pathlib import Path
from runpy import run_path
import os
import unittest

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.linalg import null_space

ref = run_path(str(Path(__file__).resolve().with_name("higgs.py")))
gamma, chir, c, eye = (ref[key] for key in ("gamma", "chir", "c", "unit"))


def close(x, y, tol=1.e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def example():
    for k, f in [(1, 2), (2, 3), (3, 5)]:
        yield ref["Vacuum"](*ref["dflat"](k, f))


class Higgs(unittest.TestCase):
    def test_local_ward_and_bv(self):
        rng = np.random.default_rng(34586)
        for r in example():
            p, k = rng.normal(size=(2, 4))
            eps = np.array([1., 1., 1., -1.])
            sb = np.diag(np.r_[eps.repeat(r.d), np.ones(2*r.n)])
            spin = c@gamma[-1]
            sf = np.kron(np.eye(r.d+r.n), spin)
            zs = list(eye)+[eye[i]+eye[j] for i, j in ref["planes"]]
            zs.append(rng.normal(size=4)+1j*rng.normal(size=4))
            for z in zs:
                v = z@c@gamma@z
                u, w, hess = r.susy(p, z)
                b = r.boson(-p)
                close(r.boson(p)@r.gauge(p), 0.)
                close(w@r.gauge(p), 0.)
                close(w.T@r.spin(-p), b@u)
                close(w.T@r.spin(k)-b@u,
                      np.einsum("i,ijk->jk", -1j*(p+k), r.current(p, z)))
                color = np.einsum("m,mak->ak", v, r.link)
                close(u@w+1j*(p@v)*np.eye(r.nb), -r.gauge(p)@color)
                closure = w@u+1j*(p@v)*np.eye(r.nf)
                close(closure, -hess@r.spin(p))
                close(-closure@np.linalg.inv(r.spin(p)), hess)
                close(u@hess, 0.)
                ur, wr, _ = r.susy(-eps*p, spin@z.conj())
                close(sb@u, -ur.conj()@sf)
                close(sf@w, wr.conj()@sb)

    def test_massive_covariance(self):
        p = np.array([-.74, .41, .25, -.87])
        p2 = p@p
        for r in example():
            d, n, j, h = r.d, r.n, r.j, r.h
            e, a = np.linalg.eigh(r.mass2)
            close(h.T@h, r.mass2)
            close(j.T@h, 0)
            masses = np.sort(np.linalg.svd(r.mass, compute_uv=False)**2)
            close(masses, np.r_[np.zeros(n-d), np.repeat(e, 2)])
            # Compare the complete observation covariance in Landau and unitary gauges.
            o = np.vstack([y.reshape(-1, r.nb) for y in r.slots(p)])
            cov = []
            for constraint in (np.einsum("i,iak->ak", p, r.link), r.j.T@r.scalar):
                l = null_space(constraint)
                val = l@np.linalg.inv(l.conj().T@r.boson(p)@l)@l.conj().T
                cov.append(o@val@o.conj().T)
            close(*cov)
            y = r.slots(p)[1]
            b = (((a.T@j.T)/np.sqrt(e)[:, None])@y).reshape(-1, r.nb)
            want = (np.kron(eye, np.diag(e/(p2+e)))
                    + np.kron(np.outer(p, p), np.diag(1/(p2+e))))
            close(b@val@b.conj().T, want)

    def test_reflected_grams(self):
        for m in (.04, .34, 2.4):
            for p in (np.zeros(3), np.array([.35, -1.1, .81])):
                w = np.sqrt(p@p+m*m)
                proca = np.block([[m*m*np.eye(3)+np.outer(p, p), -1j*w*p[:, None]],
                                  [1j*w*p[None, :], np.array([[p@p]])]])
                close(np.linalg.eigvalsh(proca), [0, m*m, m*m, m*m+2*p@p])
                spin = (c@gamma[-1]@(w*gamma[-1]+1j*ref["slash"](np.r_[p, 0])-m*eye)
                        @np.linalg.inv(c)/(2*w))
                close(spin@spin, spin)
                close(spin.conj().T, spin)
                close(np.linalg.eigvalsh(spin), [0, 0, 1, 1])

    def test_auxiliary_update(self):
        for p in [np.array([1., 2., -.5, 1.]), np.full(4, np.pi),
                  np.array([.003, .001, -.001, 0.])]:
            k = (1-np.cos(p)).sum()-1
            omega = np.sqrt(k*k+np.sin(p)@np.sin(p))
            d = (eye+(k*eye+1j*ref["slash"](np.sin(p)))/omega)/2
            s = np.linalg.inv(d)-eye
            for h in (0., .14, 1., 1.2, 7.23):
                hess = np.block([[d+h*eye, h*eye], [h*eye, (h-1)*eye]])
                result = np.linalg.inv(hess)
                inv = np.linalg.inv(eye+h*s)
                close(result[:4, :4], (1-h)*(eye+s)@inv)
                close(result[:4, 4:], h*(eye+s)@inv)
                close(result[4:, 4:], -eye-h*inv)
                close(result.reshape(2, 4, 2, 4).sum(axis=(0, 2)), s@inv)


if __name__ == "__main__":
    unittest.main()
