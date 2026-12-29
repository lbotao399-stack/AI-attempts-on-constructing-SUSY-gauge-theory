"""Sample the classical SQCD laws in sqcd_spectra.md and squark_ratios.md.

Examples
    python3 -IB squark_spectra.py SU 3 5 --draws 5000
    python3 -IB squark_spectra.py SO 3 3 --draws 500
    python3 -IB squark_spectra.py USp 2 8 --method direct

For U,SU count pairs, for SO,O,USp count individual columns.
USp c means the defining module has 2c complex components.
For n=3d draw the unit angular law. For n>3d draw the rescaled Z
of the large-box law. These are floating-point implementations of
independent rejection samplers. No finite-g Markov chain is used.
"""
import argparse
from dataclasses import dataclass
from functools import cached_property
from math import lgamma, log, pi
from pathlib import Path
from runpy import run_path

import numpy as np
from scipy.optimize import minimize
from scipy.special import betaln


@dataclass(frozen=True)
class Model:
    kind: str
    c: int
    f: int

    def __post_init__(self):
        if self.kind not in ("U", "SU", "SO", "O", "USp"):
            raise ValueError("expected U, SU, SO, O or USp")
        if not isinstance(self.c, int) or not isinstance(self.f, int):
            raise TypeError("integer size and flavors required")
        if self.c < (1 if self.kind in ("U", "USp") else 2):
            raise ValueError("trivial or invalid size")
        if self.kind == "USp" and self.f % 2:
            raise ValueError("the real spin law requires even USp flavor count")
        if self.n < 3*self.d:
            raise ValueError("n<3d: use the matrix or exceptional Abelian law")

    @property
    def beta(self):
        return {"U": 2, "SU": 2, "SO": 1, "O": 1, "USp": 4}[self.kind]

    @property
    def special(self):
        return int(self.kind == "SU")

    @property
    def paired(self):
        return self.beta == 2

    @property
    def m(self):
        return self.c*(1+(self.beta == 4))

    @property
    def n(self):
        return self.f*self.m*(1+self.paired)

    @property
    def d(self):
        return self.lie_dim(self.c)

    def lie_dim(self, i):
        if self.beta == 1:
            return i*(i-1)//2
        if self.beta == 4:
            return i*(2*i+1)
        return i*i-self.special

    @property
    def critical(self):
        return self.n == 3*self.d

    @property
    def kappa(self):
        return 1 if self.beta == 1 else 2

    @property
    def a(self):
        return self.kappa*(self.f-self.m)

    def power(self, i):
        return i*(self.a+1)+self.beta*i*(i-1)//2+self.special

    @property
    def gamma(self):
        return self.beta

    @property
    def log_cm(self):
        if self.beta == 2:
            return (self.c-self.special)*log(2)-self.special*log(self.c)
        return -(self.c*(self.c-1)*self.beta//2)*log(2)

    @property
    def log_volume(self):
        m, c, f = self.m, self.c, self.f
        log_H = (m*f*log(pi)-m*(m-1)*log(2*pi)/2
                 -sum(lgamma(f+1-i) for i in range(1, m+1)))
        size = c+self.beta*c*(c-1)//2
        log_E = (size*log(m/c)/2+(size-c)*log(2*pi)/2
                 +c*lgamma(self.beta/2)
                 -sum(lgamma(i*self.beta/2) for i in range(1, c+1)))
        return (self.d*log(2)+self.special*log(2*np.sqrt(c))
                +(1+self.paired)*log_H+log_E)

    def _spectra(self, s):
        v = np.asarray(s, dtype=float)
        if v.ndim == 0 or v.shape[-1] != self.c or not np.isfinite(v).all() or (v < 0).any():
            raise ValueError("expected c finite nonnegative eigenvalues in the last axis")
        return v

    @cached_property
    def hyperplane(self):
        if not self.special:
            raise ValueError("traceless restriction is for SU")
        q = np.zeros((self.c, self.c-1))
        for j in range(1, self.c):
            q[:j, j-1] = 1
            q[j, j-1] = -j
            q[:, j-1] /= np.sqrt(j*(j+1))
        return q

    def masses(self, s):
        """Ordered mass squares, including multiplicity, for the specified Gram."""
        s = self._spectra(s)
        i, j = np.triu_indices(self.c, k=1)
        cross = np.repeat((s[..., i]+s[..., j])/(1 if self.paired else 2),
                          self.gamma, axis=-1)
        if self.special:
            q = self.hyperplane
            diag = np.linalg.eigvalsh(q.T@(2*s[..., :, None]*q))
        elif self.beta == 1:
            diag = s[..., :0]
        elif self.beta == 4:
            diag = np.repeat(s, 3, axis=-1)
        else:
            diag = 2*s
        return np.sort(np.concatenate((cross, diag), axis=-1), axis=-1)

    @property
    def trace_coeffs(self):
        c = self.c
        if self.beta == 1:
            return (c-4)/8, 3/8, 0
        if self.beta == 4:
            return (c+2)/2, 1.5, 0
        return (2*c-24*self.special/c, 6+24*self.special/c**2, -8*self.special/c**3)

    def T(self, s, gradient=False):
        s = self._spectra(s)
        u, v, w = self.trace_coeffs
        p1 = np.sum(s, axis=-1)
        p2 = np.sum(s*s, axis=-1)
        value = (u*np.sum(s**3, axis=-1)+v*p1*p2+w*p1**3)/(16*pi*pi)
        if not gradient:
            return value
        deriv = (3*u*s*s+v*(p2[..., None]+2*s*p1[..., None])
                 +3*w*p1[..., None]**2)/(16*pi*pi)
        return value, deriv

    def finite_log(self, s, side, filtered=False):
        """Log of (prod F_N)/(det M)^2 relative to dLambda at z0, not at Z."""
        args = run_path(str(Path(__file__).with_name("sqcd_limits.py")))
        factors = args["Product"](side, filtered)
        a = self.masses(s)
        if a.ndim != 1 or not np.all(a > 0):
            raise ValueError("one regular mass spectrum required")
        return sum(factors.log(x)-2*np.log(x) for x in a)

    def _z(self, count, rng):
        if not self.special:
            return np.zeros(count)
        return 2*rng.beta(self.f-self.c+1, self.f-self.c+1, size=count)-1

    def _cholesky(self, count, rng):
        """Real/complex/quaternionic Laguerre shape with trace one."""
        i, j = np.tril_indices(self.c, k=-1)
        L = np.zeros((count, self.m, self.m), dtype=float if self.beta == 1 else complex)
        gram = self.a+1+self.beta*np.arange(self.c-1, -1, -1)/2
        diag = np.sqrt(rng.gamma(gram, size=(count, self.c)))
        v = rng.normal(scale=np.sqrt(.5), size=(self.beta, count, len(i)))
        dd = np.arange(self.m)
        if self.beta == 4:
            a, b = v[0]+1j*v[1], v[2]+1j*v[3]
            L[:, 2*i, 2*j], L[:, 2*i, 2*j+1] = a, b
            L[:, 2*i+1, 2*j], L[:, 2*i+1, 2*j+1] = -b.conj(), a.conj()
            L[:, dd, dd] = np.repeat(diag, 2, axis=-1)
        else:
            L[:, i, j] = v[0] if self.beta == 1 else v[0]+1j*v[1]
            L[:, dd, dd] = diag
        s = np.linalg.eigvalsh(L@L.conj().transpose(0, 2, 1))
        if self.beta == 4:
            s = (s[:, ::2]+s[:, 1::2])/2
        if (s <= 0).any():
            raise ArithmeticError("lost positive Gram eigenvalue at working precision")
        return s/s.sum(axis=1, keepdims=True)

    def direct(self, count, rng):
        if self.critical:
            i = np.arange(1, self.c)
            x = rng.beta(self.power(i)-2*self.lie_dim(i), self.beta+1,
                         size=(count, self.c-1))
            y = ratios(x)
            z = self._z(count, rng)
            v = -np.log(x)
            if self.special:
                v = np.column_stack((v, -np.log(np.maximum(abs(z), np.finfo(float).tiny))))
            return y, z, LogRatios(self).remainder(v)
        s = self._cholesky(count, rng)
        z = self._z(count, rng)
        logp = (self.n-self.d)/3*np.log(self.T(np.ones(self.c)/self.c)/self.T(s))
        if self.special:
            logp += np.log(self.c*s[:, 0])
            logp += (self.f-self.c)*np.log1p(-(s[:, :1]*z[:, None]/s[:, 1:])**2).sum(axis=1)
        return s, z, logp


def ratios(x):
    """x_i -> y_i = prod_{j>=i} x_j, y_c=1. Works on batches."""
    u = np.asarray(x)
    return np.concatenate((np.cumprod(u[..., ::-1], axis=-1)[..., ::-1],
                           np.ones((*u.shape[:-1], 1))), axis=-1)


class LogRatios:
    """Tangent majorant after keeping the adjacent repulsion factors exact."""
    def __init__(self, model):
        self.model = m = model
        n = m.c-1
        i = np.arange(1, m.c)
        self.dim = n+m.special
        self.rates = (m.power(i)-2*m.critical*m.lie_dim(i)).astype(float)
        self.tau = np.ones(n)
        self.powers = np.full(n, m.beta, dtype=float)
        if m.special:
            self.rates = np.append(self.rates, 1.)
            self.tau = np.append(self.tau, 2.)
            self.powers = np.append(self.powers, m.f-m.c)
        i, j = np.triu_indices(m.c, 1)
        pos = np.arange(n)
        self.pairs = ((i[:, None] <= pos) & (pos < j[:, None])).astype(float)
        self.far = self.pairs[(j-i) >= 2]
        self.start = self.pairs[i == 0]

    def remainder(self, v, derivative=False):
        """Log-concave part L(v). If requested, return its gradient too."""
        v = np.asarray(v, dtype=float)
        if not v.ndim or v.shape[-1] != self.dim or (v <= 0).any() or not np.isfinite(v).all():
            raise ValueError("positive log distances required")
        m = self.model
        x = v[..., :m.c-1]
        grad = np.zeros_like(v)
        gx = grad[..., :m.c-1]
        # Concave repulsion between non-neighbors.
        mat = x@self.far.T
        den = -np.expm1(-mat)
        value = m.beta*np.log(den).sum(axis=-1)
        if derivative:
            gx += m.beta*(np.exp(-mat)/den @ self.far)
        if m.special:
            a = m.f-m.c
            mat = 2*(v[..., -1:]+x@self.start.T)
            den = -np.expm1(-mat)
            value += a*np.log(den).sum(axis=-1)
            if derivative:
                gg = 2*a*np.exp(-mat)/den
                gx += gg@self.start
                grad[..., -1] = gg.sum(axis=-1)
        if m.critical:
            mat = np.exp(-(x@self.pairs.T))
            value -= 2*m.gamma*np.log1p(mat).sum(axis=-1)
            if derivative:
                gx += 2*m.gamma*(mat/(1+mat) @ self.pairs)
            if m.special:
                mat = np.exp(-(x@self.start.T))
                den = 1+mat.sum(axis=-1)
                value -= 2*np.log(den)
                if derivative:
                    gx += 2*(mat/den[..., None] @ self.start)
        else:
            y = ratios(np.exp(-x))
            T, dT = m.T(y, gradient=True)
            p = (m.n-m.d)/3
            value -= p*np.log(T)
            if derivative:
                gx += p*np.cumsum(dT*y, axis=-1)[..., :-1]/T[..., None]
        if derivative:
            return value, grad
        return value

    def log_density(self, v, derivative=False):
        t = self.tau*v
        den = -np.expm1(-t)
        val = np.sum(-self.rates*v+self.powers*np.log(den), axis=-1)
        if derivative:
            rest, grad = self.remainder(v, True)
            return val+rest, grad-self.rates+self.powers*self.tau*np.exp(-t)/den
        return val+self.remainder(v)

    @cached_property
    def tangent(self):
        # Any finite interior point with positive adjusted rates works.
        # Better optimization only improves expected acceptance.
        if self.dim:
            v0 = np.log1p(self.tau*self.powers/self.rates)/self.tau

            def target(lv):
                w = np.exp(lv)
                y, dy = self.log_density(w, True)
                return -y, -dy*w

            result = minimize(target, np.log(v0), jac=True, method="L-BFGS-B",
                              bounds=[(-22, 12)]*self.dim,
                              options={"gtol": 1.e-10, "ftol": 2.e-15, "maxiter": 500})
            v = np.exp(result.x)
        else:
            v = np.zeros(0)
        for _ in range(80):
            value, grad = self.remainder(v, True)
            if np.all(self.rates-grad > 0):
                return v, value, grad
            v *= 2
        raise ArithmeticError("failed to obtain integrable majorant")

    def log_envelope(self):
        """Log upper bound for J_infty or the critical unit-section integral."""
        v, value, grad = self.tangent
        m = self.model
        log_shape = (value-grad@v+m.special*log(2)
                     +np.sum(betaln((self.rates-grad)/self.tau, 1+self.powers)-np.log(self.tau)))
        if m.critical:
            return log_shape+m.log_volume+log(2)-2*m.log_cm
        return log_shape+m.log_volume+lgamma((m.n-m.d)/3)-log(3)

    def proposal(self, count, rng):
        m = self.model
        v, value, grad = self.tangent
        a = (self.rates-grad)/self.tau
        raw = rng.beta(a, self.powers+1, size=(count, self.dim))
        if np.any((raw <= 0) | (raw >= 1)):
            raise ArithmeticError("beta draw on a floating-point boundary")
        w = -np.log(raw)/self.tau
        s = ratios(raw[:, :m.c-1])
        z = (rng.choice((-1., 1.), count)*np.sqrt(raw[:, -1])
             if m.special else np.zeros(count))
        return s, z, self.remainder(w)-value-(w-v)@grad


def sample(model, draws, rng, method="tilt", max_trials=5000000):
    """Return ordered Gram eigenvalues, SU parameter and empirical acceptance."""
    if not isinstance(draws, int) or draws <= 0 or max_trials < draws:
        raise ValueError("positive draw count within trial budget required")
    if method not in ("tilt", "direct"):
        raise ValueError("unknown sampling method")
    propose = LogRatios(model).proposal if method == "tilt" else model.direct
    s, b = [], []
    attempts = accepted = 0
    max_batch = max(16, min(8192, 2000000//model.m**2))
    while accepted < draws and attempts < max_trials:
        ratio = (attempts+1)/(accepted+1)
        count = min(max_batch, max_trials-attempts,
                    max(64, int(1.1*(draws-accepted)*ratio)))
        y, z, lp = propose(count, rng)
        if np.isnan(lp).any() or (lp > 5.e-9).any():
            raise ArithmeticError("log acceptance violated the envelope")
        pick = rng.random(count) < np.exp(np.minimum(0., lp))
        attempts += count
        accepted += int(pick.sum())
        if pick.any():
            s.append(y[pick])
            b.append(z[pick])
    if accepted < draws:
        raise RuntimeError(f"{accepted}/{attempts} accepted; raise max_trials or use tilt")
    y, z = np.concatenate(s)[:draws], np.concatenate(b)[:draws]
    if model.critical:
        radius = 1/(model.kappa*y.sum(axis=1))
    else:
        radius = (rng.gamma((model.n-model.d)/3, size=draws)/model.T(y))**(1/3)
    y = radius[:, None]*y
    return y, z*y[:, 0], accepted/attempts


def row_frame(m, f, rng):
    """Uniform ordered orthonormal complex rows."""
    z = rng.normal(size=(f, m))+1j*rng.normal(size=(f, m))
    q, r = np.linalg.qr(z)
    d = np.diag(r)
    return (q*(d/abs(d))).conj().T


def symplectic_form(c):
    return np.kron(np.eye(c), np.array([[0., 1.], [-1., 0.]]))


def color_frame(model, rng):
    if model.paired:
        return row_frame(model.c, model.c, rng)
    m = model.m
    if model.beta == 1:
        q, r = np.linalg.qr(rng.normal(size=(m, m)))
        return q*np.sign(np.diag(r))
    J = symplectic_form(model.c)
    V = np.zeros((m, m), complex)
    for i in range(0, m, 2):
        v = rng.normal(size=m)+1j*rng.normal(size=m)
        for _ in range(2):
            v -= V[:, :i]@(V[:, :i].conj().T@v)
        v /= np.linalg.norm(v)
        V[:, i], V[:, i+1] = v, -J@v.conj()
    return V


def frames(model, s, b, rng):
    """Draw (Q, tildeQ) for U/SU or a single matrix for SO/O/USp."""
    s = model._spectra(s)
    if s.ndim != 1 or not np.isfinite(b) or np.min(s) <= abs(b) or (b and not model.special):
        raise ValueError("one positive Gram spectrum and admissible SU shift required")
    m, f = model.m, model.f
    V = color_frame(model, rng)
    if model.paired:
        Q = (V*np.sqrt(s+b))@row_frame(m, f, rng)
        P = (V*np.sqrt(s-b))@row_frame(m, f, rng)
        return Q, P.conj().T
    return (V*np.sqrt(np.repeat(s, m//model.c)))@row_frame(m, f, rng)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("kind", choices=("U", "SU", "O", "SO", "USp"))
    p.add_argument("size", type=int)
    p.add_argument("flavors", type=int)
    p.add_argument("--draws", type=int, default=1000)
    p.add_argument("--method", choices=("tilt", "direct"), default="tilt")
    p.add_argument("--seed", type=int, default=1262)
    p.add_argument("--max-trials", type=int, default=5000000)
    p.add_argument("--save", help="optional .npz file with s, b and mass squares")
    args = p.parse_args()
    m = Model(args.kind, args.size, args.flavors)
    rng = np.random.default_rng(args.seed)
    s, b, acceptance = sample(m, args.draws, rng, args.method, args.max_trials)
    masses = m.masses(s)
    print(m, "complex dimension", m.n, "color dimension", m.d)
    print("Angular at n=3d" if m.critical else "Large-volume Z at n>3d")
    print("draws", args.draws, "accepted fraction", round(acceptance, 6))
    print("mean norm squared", m.kappa*s.sum(axis=1).mean())
    print("lightest squared mass quartiles", np.quantile(masses[:, 0], [.25, .5, .75]))
    if not m.critical:
        print("mean T", m.T(s).mean(), "theory", (m.n-m.d)/3)
    if m.special:
        print("mean |b|", np.abs(b).mean())
    if args.save:
        np.savez(args.save, s=s, b=b, mass_squared=masses, family=m.kind,
                 size=m.c, flavors=m.f, critical=m.critical)


if __name__ == "__main__":
    main()
