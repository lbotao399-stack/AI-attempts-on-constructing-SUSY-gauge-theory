# Certified positive sign on four E07 thermal compact configurations

The CPU replay reuses the four frozen backgrounds from the E07 pointwise Stage30 sweep: seed/scale pairs $(39338,0.04)$, $(39338,0.21)$, $(762913,0.12)$, and $(762913,0.35)$ in the same site/direction iteration order on the $3^4$ lattice. The Stage30 stencil is imported unmodified from [verify_axial_mass.py at 8a3955f7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage30_20261124/wilson/axial_mass/verify_axial_mass.py#L65-L124). It uses adjoint real links, antiperiodic time along axis 0, and all twelve components per site. No source or gauge law is integrated in this check.

## Exact whole-window certificate

Interpret the IEEE reported frozen Gaussian draw components as exact rationals before exponentiating. A fundamental link with draw vector $a$ is $\exp(-i(a\cdot\sigma)/2)$, the same expression as the E07 input. The code encloses its scalar and vector quaternion coordinates by alternating rational Taylor sums through degree 12 in $z=|a|^2/4$ (each is verified in $[0,1]$), and multiplies the interval quaternions of every temporal column. This computes a rigorous lower bound on the modulus of the scalar part $w$ of the fundamental temporal holonomy in all 108 columns. It is independent of numerical singular-value and Pfaffian estimates.

For each case the code proves $|w|>1/2$. The temporal **spin-decorated** holonomy has eigenvalues of $-\operatorname{Ad}(U_0U_1U_2)$. For its charged eigenvalues the least principal absolute phase is $2\arcsin|w|>1$ (the neutral phase is $\pi$). Therefore the smallest eigenvalue of the temporal Wilson part is $>1-\cos(1/3)>1/20$, by rational sine/cosine Taylor estimates. The other spatial Wilson terms are positive semidefinite. Hence $\operatorname{Re}D_W(m)\succ [1/20-1/2592]I$ for the entire common window $[-1/2592,+1/2592]$. In particular the normalized real Pfaffian is positive by continuation from large positive mass.

The same strict sign holds on a quantitatively nonzero full-link neighborhood around each fixture: if every oriented adjoint link changes by at most $3/500$ in operator norm in one compatible gauge frame, $\|D'_W-D_W\|\le8(3/500)$, strictly below $1/20-1/2592$. This is uniform over the same mass interval and applies to real compact target fields. Gauge transforms and center dressings of a fixture are isometric comparisons: exact site-color orthogonal conjugation preserves the singular values (and Pfaffian orientation), and multiplication by independent fundamental center signs leaves the adjoint stencil unchanged. Different named seeds/scales are not claimed equivalent.

## Reproduce and interpret

Run from this package directory. The default loader is the byte-for-byte vendored pinned Stage30 source; the same source in a checkout may also be passed as an optional argument and is checked against the same SHA-256. The replay uses NumPy 2.3.5 and SymPy 1.14.0:
~~~sh
OPENBLAS_NUM_THREADS=1 python3 c14_stage30_gapped_thermal_replay.py
~~~
The verifier checks the pinned source SHA256 before import. It also explicitly eliminates the full oriented Pfaffian at $m=-1/2592,0,+1/2592$ for all four backgrounds, checks the root square against the determinant as an independent magnitude check, and repeats the normalized Pfaffian and massless smallest singular value for a center dressing and a nontrivial sitewise gauge transform. Exact whole-window positivity rests on the rational argument above, **not** numerical Pfaffian scans. The observed smallest singular values are numerical diagnostics and do not serve as the certification radius. See the replay log for values.

This certifies a subset of compact configurations and their neighborhoods, not their measure at the original coupling or any bound on $Z_{\mathrm{abs}}/Z$.
