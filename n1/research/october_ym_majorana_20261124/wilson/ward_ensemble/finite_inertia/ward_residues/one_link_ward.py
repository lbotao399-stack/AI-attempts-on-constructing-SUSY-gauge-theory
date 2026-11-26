"""One full factorization for an oriented Wilson link circle with all physical marks."""

from pathlib import Path
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from ward_sample import G5, PROJECTORS, form, hop, projections, shifts
from wilson_gauge import adjoint, curvature
from hermitian import factor_solve
from check_oriented_pfaffian import pfaffian_log

eps = np.array([[0.0, 1.0], [-1.0, 0.0]])
zero = np.zeros((2, 2))
charge = np.kron(np.block([[zero, eps], [eps, zero]]), np.eye(3))
charge_pair = np.kron(np.eye(2), charge)


def multiply(left, right):
    # Use the explicit contraction for these rectangular, interleaved Green blocks.
    return np.einsum("ik,kj->ij", left, right, optimize=False)


class WilsonLinkCircle:
    def __init__(self, links, geo, mass, site, axis, origins):
        if not np.isfinite(mass) or mass == -4:
            raise ValueError(
                "The even/odd Schur reduction requires a nonzero onsite term"
            )
        self.links = links.copy()
        self.geo, self.mass, self.site, self.axis = geo, mass, site, axis
        self.origins = tuple(origins)
        if not (0 <= site < len(links) and 0 <= axis < 4):
            raise ValueError("Expected a fine-lattice link")
        if (
            not self.origins
            or len(set(self.origins)) != len(self.origins)
            or any(x < 0 or x >= len(links) or geo[0][x, 0] != 0 for x in self.origins)
        ):
            raise ValueError(
                "Expected distinct physical source sites on time slice zero"
            )
        self.sites = (site, int(geo[1][site, axis]))
        walk, rot = shifts(links, geo)
        schur, even = form(geo, walk, rot, mass)
        selected = (*self.origins, *self.sites)
        points = len(selected)
        source = np.zeros((len(links), 4, 3, 12 * points), complex)
        identity = np.eye(12).reshape(4, 3, 12)
        for i, x in enumerate(selected):
            source[x, :, :, 12 * i : 12 * (i + 1)] = identity
        odd_source = source.copy()
        odd_source[even] = 0
        rhs = (4 + mass) * source[even] - hop(odd_source, walk, rot)[even]
        rhs = np.einsum("st,xtib->xsib", G5, rhs).reshape(len(schur), -1)
        solved, negative, logdet, _ = factor_solve(schur, np.asfortranarray(rhs))
        offset = negative - 6 * len(even)
        if offset % 2:
            raise ArithmeticError("Unpaired baseline inertia")
        self.base_sign = 1 if offset % 4 == 0 else -1
        self.base_log = logdet / 2
        solution = np.zeros_like(source)
        solution[even] = solved.reshape(len(even), 4, 3, -1)
        odd = geo[0].sum(axis=1) % 2 == 1
        solution[odd] = (source[odd] - hop(solution, walk, rot)[odd]) / (4 + mass)
        self.columns = solution.reshape(12 * len(links), -1)
        self.physical = self.columns[:, : 12 * len(self.origins)]
        self.endpoint = self.columns[:, 12 * len(self.origins) :]
        rows = np.concatenate([np.arange(12 * x, 12 * x + 12) for x in self.sites])
        self.local = self.endpoint[rows]
        self.local_source = self.physical[rows]
        self.local_skew = multiply(self.local, charge_pair.T)
        self.seam = -1 if axis == 0 and geo[0][site, 0] == geo[0][:, 0].max() else 1
        self.base_rot = adjoint(links[site, axis])
        res = (4 + mass) * solution + hop(solution, walk, rot) - source
        self.base_residual = float(
            np.max(np.linalg.norm(res.reshape(len(links) * 12, -1), axis=0))
        )
        if (
            not np.isfinite(self.base_residual)
            or self.base_residual > 1e-8
            or np.max(abs(self.local_skew + self.local_skew.T)) > 1e-8
        ):
            raise ArithmeticError(
                "Baseline physical residual or skew restriction failed"
            )

    def measure(self, q):
        if (
            np.shape(q) != (4,)
            or not np.isfinite(q).all()
            or abs(np.dot(q, q) - 1) > 2e-13
        ):
            raise ValueError("Expected a unit quaternion")
        links = self.links.copy()
        links[self.site, self.axis] = q
        change = self.seam * (adjoint(q) - self.base_rot)
        delta = np.zeros((24, 24), complex)
        delta[:12, 12:] = -np.kron(PROJECTORS[2 * self.axis], change)
        delta[12:, :12] = -np.kron(PROJECTORS[2 * self.axis + 1], change.T)
        skew = multiply(charge_pair, delta)
        if np.max(abs(skew + skew.T)) > 1e-12:
            raise ArithmeticError("Link update is not skew")
        augmented = np.block([[self.local_skew, np.eye(24)], [-np.eye(24), skew]])
        log_ratio, phase = pfaffian_log(augmented)
        if abs(phase.imag) > 1e-8:
            raise ArithmeticError("Complex Pfaffian ratio")
        sign = self.base_sign * (1 if phase.real > 0 else -1)
        multiplier = np.linalg.solve(
            np.eye(24) + multiply(delta, self.local), multiply(delta, self.local_source)
        )
        columns = self.physical - multiply(self.endpoint, multiplier)
        field, energy = curvature(links, self.geo)
        channels = np.mean(
            [
                projections(field, columns[:, 12 * i : 12 * (i + 1)], self.geo, x)
                for i, x in enumerate(self.origins)
            ],
            axis=0,
        )
        walk, rot = shifts(links, self.geo)
        full = columns.reshape(len(links), 4, 3, -1)
        res = (4 + self.mass) * full + hop(full, walk, rot)
        for i, x in enumerate(self.origins):
            res[x, :, :, 12 * i : 12 * (i + 1)] -= np.eye(12).reshape(4, 3, 12)
        residual = float(
            np.max(np.linalg.norm(res.reshape(12 * len(links), -1), axis=0))
        )
        if not np.isfinite(residual) or residual > 1e-8:
            raise ArithmeticError("Updated Wilson residual")
        return dict(
            sign=sign,
            log_abs_pf=self.base_log + log_ratio,
            channels=channels.tolist(),
            source_residual=residual,
            plaquette_price=energy / (6 * len(links)),
        )
