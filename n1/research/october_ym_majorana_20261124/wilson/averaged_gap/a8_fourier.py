"""Separable NumPy FFT on the four spatial axes of one allocated Slurm task."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from functools import partial
import numpy as np


def slab_fft(field, axes, pool, workers, inverse=False):
    if tuple(axes) != (0, 1, 2, 3) or field.ndim != 4:
        raise ValueError("A8 transform expects one four-dimensional complex field")
    transform = np.fft.ifftn if inverse else np.fft.fftn
    out = np.empty(field.shape, dtype=np.complex128)
    # Each phase partitions an untransformed axis, so the tasks write disjoint output.
    for source, split, transformed in ((field, 0, (1, 2, 3)), (out, 1, (0,))):
        bounds = np.linspace(0, field.shape[split], min(workers, field.shape[split])+1, dtype=int)
        def run(bounds_pair):
            first, last = bounds_pair
            selection = [slice(None)] * 4
            selection[split] = slice(first, last)
            key = tuple(selection)
            out[key] = transform(source[key], axes=transformed)
        list(pool.map(run, zip(bounds[:-1], bounds[1:])))
    return out


@contextmanager
def fourier_transforms(workers):
    if workers < 1:
        raise ValueError("The FFT worker count must be positive")
    if workers == 1:
        yield np.fft.fftn, np.fft.ifftn
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            yield (partial(slab_fft, pool=pool, workers=workers),
                   partial(slab_fft, pool=pool, workers=workers, inverse=True))
