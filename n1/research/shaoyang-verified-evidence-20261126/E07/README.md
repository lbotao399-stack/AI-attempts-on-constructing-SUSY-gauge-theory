# E07: finite-volume anisotropic link-box controls

Independent supporting evidence only. Fixed 3⁴ Stage30 thermal torus, all fundamental links within .01 of I, |m|≤1/2592. No actual Haar integral, complement, claim of a nonzero continuum coefficient, or E07 closure. See `e07-stage30-anisotropic-linkbox.md` and the pinned parent source extraction; human operator Shaoyang Guo, calculation by OpenAI ChatGPT (Dot).

## Offline replay

Python 3.10+; numeric requirements are NumPy and SciPy. No network protocol, authentication, or external credential is used by this package. From the repository root or any other working directory:

```sh
python3 /path/to/E07/verify.py --source-only
python3 /path/to/E07/verify.py
python3 /path/to/E07/verify.py --with-isotropic
```

Tested on Python 3.12. The checker records size and exact Git blob SHA for all three bundled Stage30 source files, pinned to commit `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`. A separate original checkout can be used for an additional same-commit comparison: `--upstream-checkout /path/to/repo --source-only`. The original files under `vendor/` are unchanged copies as source anchors, not code executed by the fixture. If source bytes are missing or changed, validation fails before the replay. The numerical fixture remains an independently written implementation of the anchored formulas.

Expected results: rank-eight two-ended Wilson perturbations; 24- or 48-dimensional lifted updates; three updated outputs agree with full factorization to within (3\times10^{-12}), and actual clover/forest/wrap incidence yields 164/324 far coordinates. Exact rational Lipschitz checks and frozen log anchors are included. Bounds are analytic; the numerical replay is not outward interval arithmetic.

The separate [one-link Haar cell preflight](e07-stage30-haar-cell-preflight.md) quantifies the limits of uniform-radius certification and supplies an independent cap geometry replay. It requires the additional mpmath dependency in requirements.txt.
