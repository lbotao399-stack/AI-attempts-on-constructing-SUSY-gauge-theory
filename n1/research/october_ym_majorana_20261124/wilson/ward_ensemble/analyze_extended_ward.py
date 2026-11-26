"""Analyze the matched finite-window Ward measurements in the three follow-up mass ensembles."""
import argparse
import gzip
import hashlib
import json
from collections import defaultdict
from pathlib import Path
import zlib

import numpy as np
from analyze_first_chains import finite_list, group_summary, one_chain, probes, ward


def endpoints(group, start, stop):
    parts = [one_chain(chain, start, stop) for chain in group]
    weights = np.array([p[0] for p in parts])
    totals = np.array([p[1] for p in parts])
    def secant(w, t):
        result = ward(w, t)
        # Same retained gauge fields at both endpoints; m_plus - m_minus = 1/2592.
        return 2592*(result[2] - result[0])
    w = weights.sum(axis=0)
    t = totals.sum(axis=0)
    leaves = np.array([secant(w-wi,t-ti) for wi,ti in zip(weights,totals)])
    steps = len(group) * (stop-start)
    measurements = np.array([steps//32, steps, steps//32])
    # Undivided elementary means and their determinants survive a zero sign sum.
    raw = ward(measurements, t)
    return dict(signed_weight_sums=w.tolist(), observations=measurements.tolist(),
                unnormalized_elementary_means=(t/measurements[:,None,None,None]).tolist(),
                unnormalized_determinants=raw[:,:,:2].tolist(),
                chain_negative_counts={str(chain[0]['seed']):p[4] for chain,p in zip(group,parts)},
                endpoint_secant=finite_list(secant(w,t)),
                secant_chain_jackknife=finite_list(np.where(np.isfinite(secant(w,t)), np.sqrt(len(parts)-1)*leaves.std(axis=0), np.nan)))


def analyze(path):
    raw = gzip.decompress(path.read_bytes())
    chains = defaultdict(list)
    centers = {810002 + 4*i+j: (-5,-6,-7)[i%3]/8 for i in range(6) for j in (0,1)}
    for line in raw.splitlines():
        payload, crc = line.rsplit(b' ',1)
        if zlib.crc32(payload) != int(crc):
            raise ValueError('Invalid worker CRC')
        row = json.loads(payload)
        seed = row['seed']
        assert seed in centers and row['step'] == 32*len(chains[seed])
        assert row['N']==6 and row['t']==2 and row['pure_sweeps']==256 and row['beta']==8
        assert row['hot']==bool(seed%2) and row['source_sites']==[0,21,111,126]
        mass = centers[seed]
        assert row['base']['m']==mass and row['base']['sign'] in (-1,1)
        if row['step']:
            assert row['kind']=='batch' and row['fraction']==0.5 and row['batch_size']==32
            assert 0<=row['negative_base_states']<=32 and 0<=row['accepted']<=32
            assert [e['m'] for e in row['endpoints']]==[mass-1/5184,mass+1/5184]
            assert all(e['sign'] in (-1,1) for e in row['endpoints'])
        else:
            assert row['kind']=='start'
        chains[seed].append(row)
    assert set(chains)==set(centers)
    lengths={rows[-1]['step'] for rows in chains.values()}
    if len(lengths)!=1:
        raise ValueError('Chains must be frozen at a common step')
    end=lengths.pop()
    assert end>=64 and end%64==0
    groups=[]
    for mass in (-5/8,-6/8,-7/8):
        for label in ('cold','hot','pooled'):
            sample=[rows for rows in chains.values() if rows[0]['base']['m']==mass
                    and (label=='pooled' or rows[0]['hot']==(label=='hot'))]
            assert len(sample)==(4 if label=='pooled' else 2)
            for start,stop in ((0,end//2),(end//2,end)):
                groups.append(dict(beta=8,base_mass=mass,initialization=label,window=[start,stop],
                                   **group_summary(sample,start,stop),**endpoints(sample,start,stop)))
    all_batches=[r for rows in chains.values() for r in rows[1:]]
    return dict(raw_sha256=hashlib.sha256(raw).hexdigest(),base_states=12*end,common_last_step=end,
                negative_base_states=sum(r['negative_base_states'] for r in all_batches),
                max_trial_source_residual=max(r['maximum_trial_residual'] for r in all_batches),
                probes=probes, mass_axis=['lower endpoint','base','upper endpoint'],
                ward_columns=['denominator','numerator','Ward mass'],groups=groups)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('checkpoint',type=Path)
    print(json.dumps(analyze(parser.parse_args().checkpoint),indent=2,allow_nan=False))
