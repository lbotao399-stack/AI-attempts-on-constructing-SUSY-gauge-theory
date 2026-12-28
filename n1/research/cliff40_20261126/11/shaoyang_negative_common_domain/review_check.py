"""Independent numerical review of finite-dimensional bounds (4)--(7).

Reviewer: OpenAI Codex /root/review, internal AI review.
No physical integration or interval arithmetic is claimed.
Run: OPENBLAS_NUM_THREADS=1 /Users/guoshaoyang/miniconda3/bin/python -B review_check.py
"""
from itertools import combinations
import numpy as np


def pf(a):
    if len(a) == 0:
        return 1
    return sum((-1)**(j+1)*a[0, j]*pf(np.delete(np.delete(a, [0, j], axis=0),
                                                     [0, j], axis=1))
               for j in range(1, len(a)))


def check_le(actual, bound):
    assert actual <= bound + 1e-8*max(1, bound), (actual, bound)


def coefficients(a):
    n = len(a)//2
    for k in range(n+1):
        for chosen in combinations(range(2*n), 2*k):
            keep = [x for x in range(2*n) if x not in chosen]
            yield k, abs(pf(a[np.ix_(keep, keep)]))


def run():
    rng = np.random.default_rng(64145)
    perturb_checks = spectral_checks = 0
    worst = 0.
    for n in range(1, 5):
        for trial in range(12):
            ac = np.kron(np.eye(n), np.array([[0., 1.], [-1., 0.]]))
            z = rng.normal(size=(2*n, 2*n)) + 1j*rng.normal(size=(2*n, 2*n))
            delta = (z-z.T)*[0., .01, 1., 10.][trial % 4]
            a = ac + delta
            d = np.linalg.svd(delta, compute_uv=False)[::2]
            e = [1.] + [0.]*n
            for x in d:
                for j in range(n, 0, -1):
                    e[j] += x*e[j-1]
            sigma = np.linalg.svd(a, compute_uv=False)[::2]
            envelope = {r: 0. for r in (.1, .5, 2.)}
            for k, actual in coefficients(a):
                bound = sum(e[:n-k+1])
                check_le(actual, bound)
                worst = max(worst, actual/bound)
                perturb_checks += 1
                check_le(actual, np.prod(sigma[:n-k]))
                spectral_checks += 1
                for r in envelope:
                    envelope[r] = max(envelope[r], r**(2*k)*actual)
            for r, actual in envelope.items():
                check_le(actual, np.prod(np.maximum(sigma, r*r)))
            check_le(abs(pf(a)-1), np.prod(1+d)-1)
    print(f'Complex-skew perturbation checks: {perturb_checks}; maximum actual/bound: {worst:.9f}')
    print(f'Actual-matrix spectral minor checks: {spectral_checks}; radii: 0.1, 0.5, 2.0')
    singular_checks = 0
    for n in (2, 3, 4):
        for small in (0., 1e-12, .03):
            # Unitary congruence preserves paired singular values; no inverse is taken.
            z = rng.normal(size=(2*n, 2*n)) + 1j*rng.normal(size=(2*n, 2*n))
            u, _ = np.linalg.qr(z)
            sigma = np.array([small] + [float(i+1) for i in range(n-1)])
            a = u @ np.kron(np.diag(sigma), np.array([[0., 1.], [-1., 0.]])) @ u.T
            ordered = np.sort(sigma)[::-1]
            for k, actual in coefficients(a):
                check_le(actual, np.prod(ordered[:n-k]))
                for r in (.1, .5, 2.):
                    check_le(r**(2*k)*actual, np.prod(np.maximum(sigma, r*r)))
                singular_checks += 1
            assert abs(next(actual for k, actual in coefficients(a) if k == n)-1.) < 1e-14
    print(f'Zero/near-zero unitary-congruence minor checks: {singular_checks}; full saturation retained')
    print('PASS: finite floating-point inequalities only; no physical probability, integral, or uniformity certificate')


if __name__ == '__main__':
    run()
