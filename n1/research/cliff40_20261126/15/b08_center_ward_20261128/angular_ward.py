"""Conditional means of complete signed Ward readouts on the eight probe bonds."""
import numpy as np
from scipy.special import ive

def angular_ward(samples, cosine, sine):
    """Return the eight-circle average and its odd-mode alternative.

    samples[e,j,...] is an original undivided row after rotating probe bond e
    through 2*pi*j/11. cosine[e]*cos(theta) + sine[e]*sin(theta) is the
    theta-dependent log Wilson weight including beta. Trailing axes are rows.
    The caller supplies oriented Berezin minors at each rotation even when
    the vacuum Pfaffian vanishes. The common unmarked gauge normalization
    can be restored after averaging.
    """
    samples = np.asarray(samples)
    cosine, sine = np.asarray(cosine, dtype=float), np.asarray(sine, dtype=float)
    if samples.shape[:2] != (8, 11) or cosine.shape != (8,) or sine.shape != (8,):
        raise ValueError("Expected eight probe bonds and eleven rotations on each")
    if not all(np.isfinite(v).all() for v in (samples, cosine, sine)):
        raise ValueError("Nonfinite orbit weight or row")
    if not np.array_equal(samples[:, 0], np.broadcast_to(samples[0, 0], samples[:, 0].shape)):
        raise ValueError("Each circle must include the same base field")
    z = np.hypot(cosine, sine)
    phase = np.arctan2(sine, cosine)
    modes = np.array([0,1,2,3,4,5,-5,-4,-3,-2,-1])
    multiplier = (ive(np.abs(modes), z[:, None]) / ive(0, z[:, None])
                  * np.exp(1j * phase[:, None] * modes))
    coeff = np.fft.fft(samples, axis=1) / 11
    full = np.einsum("ek,ek...->...", multiplier, coeff) / 8
    odd = np.einsum("ek,ek...->...", multiplier * (modes % 2), coeff) / 2
    return (full.real, odd.real) if np.isrealobj(samples) else (full, odd)
