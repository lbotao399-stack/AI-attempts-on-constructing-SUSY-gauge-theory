"""Read disjoint Wilson input cubes on a hash-checked HiRep field."""
import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import struct
import subprocess
import tempfile

import numpy as np


def packed_trials(field_path, solver, ell, steps, seed, expected):
    with field_path.open('rb') as stream:
        assert hashlib.file_digest(stream, 'sha256').hexdigest() == expected
        stream.seek(0)
        colors, n, *sides = struct.unpack('>5I', stream.read(20))
    assert colors == 2 and sides == [n]*3 and 2*ell < n
    assert field_path.stat().st_size == 28+128*n**4
    field = np.memmap(field_path, offset=28, dtype='>f8', shape=(n,n,n,n,4,4), mode='r')
    centers = range(ell, n-ell+1, 2*ell)
    with tempfile.TemporaryDirectory() as directory:
        box = Path(directory)/'box'
        for i, center in enumerate(product(centers, repeat=4)):
            axes = [(v+np.arange(-ell,ell+1)) % n for v in center]
            field[np.ix_(*axes)].transpose(3,2,1,0,4,5).astype('<f8').tofile(box)
            trial_seed = seed+i
            result = subprocess.check_output([str(solver),str(box),str(ell),str(steps),
                                              str(trial_seed),'1'],text=True)
            hi, lo, rayleigh, residual, _, _ = result.split()
            upper, lower = (Fraction.from_float(float.fromhex(x)) for x in (hi,lo))
            assert upper >= 0 and lower > 0
            print(json.dumps(dict(field_sha256=expected,period=n,ell=ell,steps=steps,
                                  trial_seed=trial_seed,center=center,numerator_upper=hi,
                                  denominator_lower=lo,rayleigh=float(rayleigh),
                                  residual=float(residual))),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('field',type=Path)
    parser.add_argument('solver',type=Path)
    parser.add_argument('ell',type=int)
    parser.add_argument('steps',type=int)
    parser.add_argument('seed',type=int)
    parser.add_argument('sha256')
    args=parser.parse_args()
    packed_trials(args.field,args.solver.resolve(),args.ell,args.steps,args.seed,args.sha256)
