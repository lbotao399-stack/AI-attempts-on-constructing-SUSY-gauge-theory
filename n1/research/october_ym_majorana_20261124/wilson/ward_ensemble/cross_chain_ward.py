"""Estimate the base-mass Ward determinants with products from distinct seeds."""
import argparse
import json
from pathlib import Path

import numpy as np

from analyze_first_chains import one_chain, probes
from analyze_mass_scan import read_recorded_chains


def determinants(left, right):
    """Bilinear Ward denominator and numerator, for each of the three probes."""
    mass, _, current = left.transpose(1, 0, 2)
    mixing = right[:, 1]
    return np.stack((mass[:, 0] * mixing[:, 1] - mass[:, 1] * mixing[:, 0],
                     current[:, 1] * mixing[:, 0] - current[:, 0] * mixing[:, 1]), axis=-1)


def cross_products(strata):
    """Each initialization retains weight one half in the combined estimate."""
    weight = 1 / len(strata)**2
    result = np.zeros((3, 2))
    for a, first in enumerate(strata):
        for b, second in enumerate(strata):
            distinct = [(left, right) for i, left in enumerate(first)
                        for j, right in enumerate(second) if a != b or i != j]
            if not distinct:
                raise ValueError('Two independent chains per initialization are required')
            result += weight * np.mean([determinants(left, right) for left, right in distinct], axis=0)
    return result


def summarize(strata):
    observed = cross_products(strata)
    variance = np.zeros_like(observed)
    deletions = []
    for i, group in enumerate(strata):
        leave_one = []
        for seed in range(len(group)):
            remaining = list(strata)
            remaining[i] = [v for j, v in enumerate(group) if j != seed]
            leave_one.append(cross_products(remaining))
        deletions.extend(leave_one)
        variance += (len(group) - 1) * np.var(leave_one, axis=0)
    return dict(cross_products=observed.tolist(), stratified_chain_jackknife=np.sqrt(variance).tolist(),
                leave_one_min=np.min(deletions, axis=0).tolist(), leave_one_max=np.max(deletions, axis=0).tolist())


def replay(path):
    chains, end, digest = read_recorded_chains(path)
    if end % 64:
        raise ValueError('Half-windows must end on complete 32-step batches')
    records = []
    for start, stop in ((0, end//2), (end//2, end)):
        for beta in (4, 8):
            for mass in (-1/5184, -2/beta, -3/beta, -4/beta):
                samples = [rows for rows in chains.values() if rows[0]['beta'] == beta and rows[0]['base']['m'] == mass]
                strata = [[one_chain(rows, start, stop)[1][1] / (stop-start) for rows in samples
                           if rows[0]['hot'] == hot] for hot in (False, True)]
                assert [len(s) for s in strata] == [4, 4]
                for label, selected in (('cold', strata[:1]), ('hot', strata[1:]), ('pooled', strata)):
                    records.append(dict(window=[start, stop], beta=beta, mass=mass, initialization=label,
                                        **summarize(selected)))
    return dict(raw_sha256=digest, common_last_step=end, probes=probes,
                columns=['signed denominator times mean sign squared', 'signed numerator times mean sign squared'],
                groups=records)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint', type=Path)
    print(json.dumps(replay(parser.parse_args().checkpoint), indent=2, allow_nan=False))
