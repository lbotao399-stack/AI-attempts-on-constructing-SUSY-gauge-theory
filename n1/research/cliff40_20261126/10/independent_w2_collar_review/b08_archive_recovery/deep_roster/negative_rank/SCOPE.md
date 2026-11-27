# Native N2 AP half-turn: exact real-mass corank certificate
Source pin 9862aa2a5fe6493ebf35960501100dab6570dc5f. For pairwise commuting adjoint/AP shifts, use common unitary characters exp(i theta_mu). Wilson spin block is [m+sum(1−cos theta_mu)]I plus a Clifford vector with eigenvalues ±i sqrt(sum sin² theta_mu). At real m a zero requires all sines zero and vanishing scalar; then all four spin directions are in the kernel. Thus even at negative masses corank is a multiple of four. In signed diagonal N2 seam twists, shift square −1 excludes the whole color. Each remaining color contributes 4 binom(4,k) at m=−2k. Exact native signed-character check in signed_fourier.py.

Nonflat extension: temporal wrap quaternion (0,1,0,0), spatial axis-1 quaternion (0,0,1,0) on every x0=1. Adjoint 01 plaquette diag(-,+,-); T0,T1 do not commute on colors 0,2. Fourier in spatial lambda_j=±1 leaves temporal 2×2:
- Color 0: T0=J=[[0,1],[-1,0]], T1=lambda1 Z. After diagonal gamma0, aI−lambda1 Z±J, a=m+4−lambda2−lambda3. Q=−lambda1 Z±J is nonzero with Q²=0, hence this contributes coranks 8,16,8 at m=−2,−4,−6.
- Color 1: ordinary shifts, 4 binom(4,k) at m=−2k.
- Color 2: T0=X (swap), T1=lambda1 Z. The correction −X−lambda1 Z is traceless and squares to 2I. Roots m in {−2,−4,−6}±sqrt(2) contribute 8,16,8 modes per root. The only open (-1,0) singular point is m=−2+sqrt(2), exact corank 8. This is an actual physical half-turn field, no native solve or factorization.

Pointwise color-diagonal links need not commute: the nonflat fixture demonstrates that distinction. A two-mode candidate likely must break the remaining independent spin and spectator-character degeneracies with multiple active noncommuting directions. Then certify a root and an oriented nonzero (n−2) minor. The present no-go applies to commuting shifts and this specific flux fixture, not all half-turn gauge fields or all negative masses.


Portable replay: python -W error -B signed_fourier.py PATH_FROZEN_NATIVE, and same invocation for flux_blocks.py. Use Python with NumPy/SciPy for frozen transport. Both JSON receipts match exact replay.
