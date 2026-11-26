"""Compare a 48-column Schur measurement with full Wilson solves and translated fields."""

from itertools import combinations
from pathlib import Path
import os
import sys
from unittest.mock import patch

import numpy as np
from scipy.sparse import coo_matrix

here = Path(__file__).resolve().parent
target = here if (here / 'ward_sample.py').exists() else (
    here.parent / 'susy/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble')
sys.path.insert(0, str(target))
from wilson_gauge import curvature, geometry, initial
from ward_sample import measure
import markov


sigma = np.array([[[0., 1.], [1., 0.]], [[0., -1j], [1j, 0.]], [[1., 0.], [0., -1.]]])
zero = np.zeros((2, 2))
gamma = [np.diag([1, 1, -1, -1])] + [np.block([[zero, 1j*p], [-1j*p, zero]]) for p in sigma]
planes = list(combinations(range(4), 2))
two = [gamma[r] @ gamma[s] for r, s in planes]
charge = np.block([[zero, 1j*sigma[1]], [1j*sigma[1], zero]])


def original_dirac(u, geo, m):
    sites, forward, _ = geo
    n = 1 + max(sites[:, 0])
    links = u[..., 0, None, None]*np.eye(2) - 1j*np.einsum('...i,ijk->...jk', u[..., 1:], sigma)
    rotation = np.einsum('kij,...jp,lpq,...iq->...kl', sigma, links, sigma, links.conj()).real/2
    rows, cols, values = [], [], []
    def add(x, y, block):
        i, j = np.nonzero(block)
        rows.extend(12*x+i)
        cols.extend(12*y+j)
        values.extend(block[i, j])
    for x in range(len(sites)):
        add(x, x, (4+m)*np.eye(12))
        for mu in range(4):
            y = forward[x, mu]
            sign = -1 if mu == 0 and sites[x, 0] == n-1 else 1
            add(x, y, -sign*np.kron((np.eye(4)-gamma[mu])/2, rotation[x, mu]))
            add(y, x, -sign*np.kron((np.eye(4)+gamma[mu])/2, rotation[x, mu].T))
    return coo_matrix((values, (rows, cols)), shape=(12*len(sites),)*2).tocsr()


def spin_row(field, matrices):
    return np.einsum('pi,pab->abi', field, matrices).reshape(4, 12)


def literal_channels(field, propagators, geo, origin):
    volume = len(field)
    t = (1+max(geo[0][:, 0]))//3
    electric = spin_row(field[origin, :3], two[:3])
    magnetic = spin_row(field[origin, 3:], two[3:])
    cov = np.kron(np.linalg.inv(charge), np.eye(3))
    right = [cov @ row.T for row in (electric, magnetic, electric+magnetic)]
    out = np.zeros((3, 3, 2), complex)
    for x, (date, *_) in enumerate(geo[0]):
        d = propagators[12*x:12*x+12]
        chi = spin_row(field[x], two)
        mix = spin_row(field[x, :3], gamma[1:])
        supercurrent = spin_row(field[x], [g @ gamma[0] for g in two])
        difference = (int(date == t+1)-int(date == t-1))/2
        for k, left in enumerate((chi, mix, supercurrent)):
            weight = float(date == t) if k == 0 else difference
            if weight:
                for j, transposed_source in enumerate(right):
                    contraction = left @ d @ transposed_source
                    out[j, k] += weight*np.array([np.trace(charge @ contraction),
                                                  np.trace(charge @ gamma[0] @ contraction)])
    assert volume == len(geo[0]) and np.max(abs(out.imag)) < 3e-11
    return out.real


def check_mass_routing():
    points = [(0, 0, 0, 0), (0, 0, 3, 3), (0, 3, 0, 3), (0, 3, 3, 0)]
    expected_sites = tuple(np.ravel_multi_index(c, (6,)*4) for c in points)
    seen = set()
    for seed in range(16):
        calls, records = [], []
        def fake_measure(u, geo, m, origins):
            calls.append((m, origins))
            return dict(m=m, sign=1 if m == 0 else -1, log_abs_pf=0.,
                        channels=np.zeros((3, 3, 2)).tolist(),
                        source_residual=0., minimum_abs_pivot=1.)
        env = dict(SLURM_PROCID='0', WARD_SEED=str(seed), WARD_WARM='0', WARD_STEPS='1',
                   WARD_STRIDE='1', WARD_FRACTION='0.5', WARD_MASS_SCAN='yes', WARD_SOURCES='4')
        with patch.dict(os.environ, env), patch.object(markov, 'measure', fake_measure), \
                patch.object(markov, 'sweep', return_value=0.), patch.object(markov, 'emit', records.append):
            markov.main()
        base = calls[0][0]
        assert [v for v, _ in calls] == [base, base, base-1/5184, base+1/5184]
        assert all(sites == expected_sites for _, sites in calls)
        assert len(records) == 2 and records[1]['negative_base_states'] == 1
        seen.add((records[0]['beta'], records[0]['hot'], base))
    assert seen == {(beta, hot, m) for beta in (4, 8) for hot in (False, True)
                    for m in (-1/5184, -2/beta, -3/beta, -4/beta)}


def main():
    check_mass_routing()
    print('16 seed residues passed independent center/endpoint and spatial-origin routing checks.')
    n, mass = 4, -0.75
    geo = geometry(n)
    u = initial(n, np.random.default_rng(247531), True)
    coords = [(0, 0, 0, 0), (0, 0, 2, 2), (0, 2, 0, 2), (0, 2, 2, 0)]
    origins = [int(np.ravel_multi_index(c, (n,)*4)) for c in coords]
    result = measure(u, geo, mass, origins)
    d = original_dirac(u, geo, mass)
    field = curvature(u, geo)[0]
    direct, shifted = [], []
    max_residual = 0.
    for origin, shift in zip(origins, coords):
        rhs = np.zeros((d.shape[0], 12), complex)
        rhs[12*origin:12*origin+12] = np.eye(12)
        columns = np.zeros_like(rhs)
        for iteration in range(200):
            residual = rhs - d @ columns
            error = np.max(np.linalg.norm(residual, axis=0))
            if error < 5e-13:
                break
            columns += residual/(4+mass)
        assert error < 5e-13
        max_residual = max(max_residual, error)
        direct.append(literal_channels(field, columns, geo, origin))
        translated = np.roll(u.reshape((n,)*4+(4, 4)),
                             tuple(-a for a in shift), axis=(0, 1, 2, 3)).reshape(u.shape)
        shifted.append(np.asarray(measure(translated, geo, mass)['channels']))
    assert np.max(abs(np.asarray(direct)[0]-np.asarray(direct)[1])) > 1e-3
    translate_error = np.max(abs(np.asarray(shifted)-direct))
    block_error = np.max(abs(np.mean(direct, axis=0)-result['channels']))
    assert translate_error < 2e-10 and block_error < 2e-10
    assert max_residual < 2e-12 and result['source_residual'] < 1e-11
    print(f'4 origins, 48 full Wilson residuals <= {max_residual:.5g}, '
          f'72 translated channels <= {translate_error:.5g}, '
          f'18 mean channels <= {block_error:.5g}, Schur residual {result["source_residual"]:.5g}.')


if __name__ == '__main__':
    main()
