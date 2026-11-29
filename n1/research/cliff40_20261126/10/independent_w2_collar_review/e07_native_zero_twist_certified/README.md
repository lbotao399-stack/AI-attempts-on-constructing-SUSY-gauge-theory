# E07: a certified native zero-twist charged sector

This receipt evaluates one spatial Bloch sector of the unchanged original charged Wilson–Majorana operator on the already pinned coherent Cartan background. It does not approximate the full exterior law with that sector. The two immutable inputs are:

- [Coherent field and ordered source geometry](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4ea9ca37436d5b89afd4bcfc754fe3261d0af1a0/n1/research/cliff40_20261126/10/independent_w2_collar_review/e07_fixed_coherent_magnetic_field/packet/COHERENT.md).
- [Original Ward source and orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4ea9ca37436d5b89afd4bcfc754fe3261d0af1a0/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).

At mass -1/2592, AP time seam and periodic zero spatial twist, the charge-plus cell (36,12,3,3) has 15,552 spin degrees of freedom and 217,728 nonzeros. The four right-hand sides are the two Wilson-projector ports at each end of the actual marked link, not a plane-wave averaged source. The compression is H=V D_+(1)^(-1) U.

GMRES supplies candidate dyadic solutions, not the certificate. An independent signed integer stencil computes their exact squared residuals. The AP accretive gap is >1/330: the spatial contributions to the real quadratic form are nonnegative unitary shifts, while time gives at least 1-cos(pi/36) minus the mass shift. All four residuals are <1.18e-11. The exact V V* = I/2 identity bounds the compression error by the solve error, <3.90e-9. Forward and backward imaginary diagonal centers are respectively -/+7881507/35184372088832; their certified radius is <1947/500000000000, so the sector signs are strict. The exact replay also checks the integer overflow guard and the rational lower bound on the gap.

Replay with local copies of the two pinned documents in the order above:

    CUDA_VISIBLE_DEVICES='' python -I -B -W error packet/verify.py COHERENT.md current_and_ward.md

The script pins both input digests before constructing the stencil. The single-core SciPy GMRES uses an equivalent einsum contraction, and its result is checked independently by the integer residual. See replay.txt for the measured output.

This is one of 432 spatial Bloch sectors. The other sectors can cancel this sign. Neither the full conditional harmonic coefficients, the full interacting law, nor a uniform Ward bound has been evaluated.
