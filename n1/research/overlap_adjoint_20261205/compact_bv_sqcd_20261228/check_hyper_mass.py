"""Full AP Pfaffians and the root Jacobian on mixed hypermultiplet vacua."""
from pathlib import Path
from runpy import run_path
from unittest import TestCase, main

import numpy as np

m = run_path(str(Path(__file__).with_name("hyper_model.py")))
op = m["op"]
shape, volume = (2,)*4, 16


def log_free(transports):
    D = op["overlap"](transports, shape)[0]
    C = op["spin_lift"](op["C"], volume, transports.shape[-1])
    out = []
    for K in D, np.eye(len(D))-D:
        phase, logabs = op["log_pfaffian"](C@K)
        np.testing.assert_allclose(phase, 1., atol=1.e-10)
        out.append(logabs)
    return out


def leading(h, q, g, a_links, m_links, charged):
    sigma, vH = np.linalg.svd(h.vertex(q, g))[1:]
    keep = sigma > 1.e-10
    v = vH.conj().T
    a, b = len(sigma)-keep.sum(), keep.sum()
    f0, c0 = log_free(np.ones((volume, 4, 1, 1)))
    log0 = 2*volume*np.log(sigma[keep]).sum()+a*f0
    if charged:
        # Only W is massive, with its actual residual links.
        assert b == h.h
        log0 += log_free(m_links)[1]
    else:
        log0 += b*c0
    return log0, v, keep


def actual(h, q, g, a_links, m_links, s, v, keep):
    # Bounded nonconstant tangent displacement. All rays remain flat.
    shift = np.linspace(0., .19, volume)
    phi = (s+shift)[:, None]*q
    A = h.doubled(shape, a_links, m_links, phi, g, summed=True)
    r = h.d+h.n
    multiplier = np.where(keep, 1/np.sqrt(s), 1.)
    trans = v*multiplier[None, :]
    ga = np.arange(4*volume*h.d).reshape(volume, 4, h.d)+4*volume*h.d
    ma = np.arange(4*volume*h.n).reshape(volume, 4, h.n)+4*volume*(2*h.d+h.n)
    # Change both chiral halves of L only. Its unscaled unitary determinant is 1.
    for B in np.concatenate((ga, ma), axis=2):
        for j in range(4):
            u = trans if j < 2 else trans.conj()
            i = B[j]
            A[i] = u.T@A[i]
            A[:, i] = A[:, i]@u
    np.testing.assert_allclose(A.T, -A, rtol=1.e-11, atol=1.e-9)
    assert len(A) == 8*volume*r
    return op["log_pfaffian"](A)


class HyperMass(TestCase):
    def test_full_boxes(self):
        rng = np.random.default_rng(468)
        for n, f, p, unitary in [(1, 1, 0, True), (1, 2, 1, True), (2, 2, 2, False)]:
            h, q = m["flat_pair"](n, f, p, unitary)
            g = .77
            adj = np.broadcast_to(np.eye(h.d), (volume, 4, h.d, h.d))
            transports = np.broadcast_to(np.eye(h.h), (volume, 4, h.h, h.h))
            if p == 0:
                angles = rng.normal(size=4)+rng.uniform(-1.e-5, 1.e-5, (volume, 4))
                transports = op["realify"](np.exp(1j*angles)[..., None, None])
            log0, v, keep = leading(h, q, g, adj, transports, p == 0)
            if n == 1 and p == 1:
                # Light space is not conjugation-stable in the original real basis.
                light = v[:, ~keep]
                self.assertGreater(np.linalg.norm(v[:, keep].conj().T@light.conj()), .8)
            errors = []
            for s in (512., 8192.):
                phase, logabs = actual(h, q, g, adj, transports, s, v, keep)
                errors.append(abs(phase*np.exp(logabs-log0)-1))
            print("U" if unitary else "SU", n, f, p, "massive", int(keep.sum()),
                  "relative errors", list(map(float, errors)))
            self.assertLess(errors[-1], .02)
            self.assertLess(errors[-1], errors[0]/5)


if __name__ == "__main__":
    main()
