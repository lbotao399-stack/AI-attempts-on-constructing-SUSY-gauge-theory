"""Find an active single-link circle, then interpolate its physical cofactors."""

import hashlib
import json
import os
import traceback
import zlib
import numpy as np
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from hermitian import factor_solve
from ward_sample import form, measure, shifts
from wilson_gauge import geometry, initial, sweep


def emit(row):
    row.update(job=os.environ.get("SLURM_JOB_ID", "local"))
    blob = json.dumps(row, separators=(",", ":"), allow_nan=False).encode()
    print((blob + b" " + str(zlib.crc32(blob)).encode()).decode(), flush=True)


def rational_links(u):
    # With the sign of the scalar part chosen positive, stereographic
    # coordinates have length <= 1. The inverse chart is a rational SU(2) point.
    scale = 1 << 28
    sign = np.where(u[..., 0] >= 0, 1, -1)
    v = u * sign[..., None]
    t = np.rint(scale * v[..., 1:] / (1 + v[..., :1])).astype(np.int64)
    t2 = np.sum(t * t, axis=-1)
    numerators = (
        np.concatenate(((scale * scale - t2)[..., None], 2 * scale * t), axis=-1)
        * sign[..., None]
    )
    denominators = scale * scale + t2
    return numerators, denominators


def prefix_field(q, length):
    result = np.zeros_like(q).reshape(-1, 4)
    result[:, 0] = 1
    result[:length] = q.reshape(-1, 4)[:length]
    return result.reshape(q.shape)


def orientation(q, geo, mass):
    h, _ = form(geo, *shifts(q, geo), mass)
    rhs = np.zeros((len(h), 1), dtype=complex, order="F")
    _, negative, logdet, pivot = factor_solve(h, rhs)
    offset = negative - len(h) // 2
    if offset % 2:
        raise ArithmeticError("Unpaired proposed inertia")
    return dict(
        negative=negative,
        sign=1 if offset % 4 == 0 else -1,
        log_abs_pf=logdet / 2,
        min_pivot=pivot,
    )


def identify(q, geo, mass):
    left, right = 0, 4 * len(q)
    endpoint = {}

    def at(i):
        if i not in endpoint:
            endpoint[i] = orientation(prefix_field(q, i), geo, mass)
            emit(dict(kind="prefix", length=i, **endpoint[i]))
        return endpoint[i]["sign"]

    if at(left) * at(right) != -1:
        raise ValueError("Endpoint orientations agree")
    while right - left > 1:
        middle = (left + right) // 2
        if at(middle) == at(left):
            left = middle
        else:
            right = middle
    return left, right


def circle_field(base, index, axis, theta):
    u = base.copy()
    q = u.reshape(-1, 4)[index]
    q[0] = np.cos(theta)
    q[1:] = np.sin(theta) * axis
    return u


def evaluate(series, theta):
    modes = np.fft.fftfreq(len(series)) * len(series)
    return np.real(np.tensordot(np.exp(1j * modes * theta), series, axes=1))


def main():
    seed = 810019
    geo = geometry(6)
    mass = -3 / 4
    rng = np.random.default_rng(seed)
    u = initial(6, rng, True)
    for _ in range(256):
        sweep(u, geo, 8, rng)
    num, den = rational_links(u)
    q = num / den[..., None]
    emit(
        dict(
            kind="chart",
            seed=seed,
            scale=1 << 28,
            numerator_sha256=hashlib.sha256(num.astype("<i8").tobytes()).hexdigest(),
            denominator_sha256=hashlib.sha256(den.astype("<i8").tobytes()).hexdigest(),
            max_sample_chord=float(np.linalg.norm(q - u, axis=-1).max()),
        )
    )
    left, right = identify(q, geo, mass)
    axis = q.reshape(-1, 4)[left, 1:]
    axis = axis / np.linalg.norm(axis)
    base = prefix_field(q, left)
    n = 16
    # Two held-out phases test the geometric coefficient ceiling, separately
    # from the Fourier interpolation nodes used to find candidate real poles.
    phases = [2 * np.pi * k / n for k in range(n)] + [0.123456789, 0.543210987]
    rows = []
    for theta in phases:
        a = measure(circle_field(base, left, axis, theta), geo, mass, (0, 21, 111, 126))
        emit(dict(kind="phase", link=left, theta=theta, **a))
        rows.append(a)
    anchor = max(a["log_abs_pf"] for a in rows)
    pf = np.array([a["sign"] * np.exp(a["log_abs_pf"] - anchor) for a in rows])
    cof = pf[:, None, None, None] * np.array([a["channels"] for a in rows])
    modes = (np.fft.fftfreq(n) * n).astype(int)
    P = np.fft.fft(pf[:n]) / n
    C = np.fft.fft(cof[:n], axis=0) / n
    p_out = max(abs(P[(abs(modes) > 4) | (modes % 2 != 0)]))
    c_out = np.max(abs(C[abs(modes) > 6]))
    P[(abs(modes) > 4) | (modes % 2 != 0)] = 0
    C[abs(modes) > 6] = 0
    held = []
    for i in range(n, len(phases)):
        held.append(
            [
                float(abs(evaluate(P, phases[i]) - pf[i])),
                float(np.max(abs(evaluate(C, phases[i]) - cof[i]))),
            ]
        )
    roots = np.roots([P[k % n] for k in (4, 2, 0, -2, -4)])
    for root in roots:
        if abs(abs(root) - 1) > 1e-6:
            continue
        for theta in (np.angle(root) / 2, np.angle(root) / 2 + np.pi):
            emit(
                dict(
                    kind="candidate_root",
                    link=left,
                    theta=float(theta),
                    pf=float(evaluate(P, theta)),
                    slope=float(evaluate(1j * modes * P, theta)),
                    cofactors=evaluate(C, theta).tolist(),
                )
            )
    emit(
        dict(
            kind="circle_check",
            link=left,
            held_out=held,
            forbidden_pf=float(p_out),
            forbidden_cofactor=float(c_out),
            cofactor_scale=float(np.max(abs(cof))),
            log_abs_reference=anchor,
            roots=[[float(x.real), float(x.imag)] for x in roots],
        )
    )


if __name__ == "__main__":
    try:
        main()
    except Exception:
        emit(dict(kind="failure", traceback=traceback.format_exc()))
        raise
