"""Run and archive the two thermal 6^4 finite-field checks, one field at a time."""
import base64
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import platform
import tempfile
import traceback
import zlib

import numpy as np
from certify_inertia import build_lib, orient
from wilson_gauge import curvature, geometry, initial, sweep


def emit(seed, record):
    record = dict(job=os.environ.get('SLURM_JOB_ID', 'local'), seed=seed, **record)
    payload = json.dumps(record, separators=(',', ':'), allow_nan=False).encode()
    print((payload + b' ' + str(zlib.crc32(payload)).encode()).decode(), flush=True)


def archive(seed, storage, data):
    compressed = zlib.compress(data, 9)
    size = 1800
    for i in range(0, len(compressed), size):
        emit(seed, dict(kind='field_chunk', storage=storage, offset=i,
                        payload=base64.b64encode(compressed[i:i+size]).decode()))
    return dict(sha256=hashlib.sha256(data).hexdigest(), byte_length=len(data), compressed_bytes=len(compressed))


def run():
    geo = geometry(6)
    complete = True
    with tempfile.TemporaryDirectory(prefix='b08-inertia.') as directory:
        lib = build_lib(Path(directory) / 'product_bound.so')
        for seed, mass in ((810019, Fraction(-6,8)), (810011, Fraction(-7,8))):
            try:
                rng = np.random.default_rng(seed)
                u = initial(6, rng, True)
                for _ in range(256):
                    sweep(u, geo, 8, rng)
                if not (np.isfinite(u).all() and np.max(np.abs(u)) < 2 and
                        np.min(np.max(np.abs(u), axis=-1)) >= 7/16):
                    raise ValueError('Quaternion normalization estimate failed')
                p = np.rint(u * (1 << 27)).astype('<i4')
                raw = archive(seed, 'f64', u.astype('<f8').tobytes())
                ints = archive(seed, 'i32', p.tobytes())
                emit(seed, dict(kind='input', mass=str(mass), beta=8, pure_sweeps=256, shape=list(p.shape),
                                float64=raw, int32=ints, plaquette_price=curvature(u, geo)[1] / (6 * len(u)),
                                numpy=np.__version__, machine=platform.machine(), threads=os.getenv('OMP_NUM_THREADS')))
                result = orient(p, 6, mass, 25, Fraction(1,4096), lib,
                                notify=lambda row: emit(seed,row), sample_error=Fraction(1024,1<<27))
                emit(seed, dict(kind='certificate', **result))
                complete = complete and result['normalized_sample_certified']
            except Exception:
                emit(seed, dict(kind='failure', traceback=traceback.format_exc()))
                complete = False
    return 0 if complete else 1


if __name__ == '__main__':
    raise SystemExit(run())
