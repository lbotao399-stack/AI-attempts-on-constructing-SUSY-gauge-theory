# Two Ward clocks with one reflection at matched sea and valence mass

Wilson–Majorana B08, [Issue 107][issue], input [f6d89891][input]. Human operator Li Botao. OpenAI Codex calculation. Separate internal OpenAI Codex reviewer `scope_review` rederived the reflection law, checked the six field hashes and replayed both physical clock placements from the original rows. In the November massive-QCD prescription, the transported mark multiplies the density on its own run. The chiral SU(5) buffered functional derives its square bound by reflecting a mark in its support band. Here the same-density and reflection steps apply to the original adjoint Wilson operator, its signed Majorana cofactor and the separated physical currents. [QCD calibration, lines 158–171][qcd] · [SU(5) reflected mark, lines 22–29 and 49–69][chiral]

**Clock placement.** Use the original [two-clock identity][contrast] for the numerator $P/Z_N^2$ at $m=-1/2$. Here $Z_N$ is the signed vacuum, $3\mid N$, $N\ge36$, $t=N/3$ and $\beta=4\log N$. In the earlier clock take the source and sink at $(0,t-1)$. In the later clock take them at $(-1,t)$. Their positive lifted lags are $t-1,t+1$. The two endpoints of *each* pair interchange under the same lattice reflection $s\mapsto t-1-s$. Each moved reading has its original expectation by temporal translation. Linearity within each single-history row and independence between the two histories give the same integrated determinant. Averaging over source origins from a set invariant under $h\mapsto-h$ also works, with the two pairs translated together by each $h$. At $N=36$ the calculation uses $h=0,9,18,27$. The temporal fermion lift at $-1$ uses the antiperiodic sign.

Write $G^{(h)}_{\sigma,XY}(k;U)$ for the [original ordered reading][planes], with gauge field $U$, projected temporal spin $\sigma=\pm1$, sink blade $X$ and source blade $Y$ in $\{E,B\}$, source time $h$ and positive lifted lag $k$. Both spatial sheets have the original combined factor $N^{-3}$. At a single clock let $\theta$ reflect about the midpoint of its endpoints. In coordinates centered on a source at zero, the reflected temporal link at time $s$ is the adjoint of the original link at $k-s-1$. Each spatial link is read at $k-s$. Then
$$
 G^{(0)}_{\sigma,XY}(k;\theta U)
 =\overline{G^{(0)}_{\sigma,YX}(k;U)}.
$$
Indeed the unitary $\gamma_5\gamma_0$ reverses $\gamma_0$, preserves the spatial gamma matrices, and accounts for the reversed electric four-leaf curvature and the preserved magnetic curvature. Pullback interchanges the lifted endpoints. Next $D_W^\dagger=\gamma_5D_W\gamma_5$ restores the spin projector and takes the adjoint of the propagator. The two anti-Hermitian blades contribute two minus signs. Exchanging the spatial sums preserves $-\sigma/N^3$ in the ordered trace. For base origin $h$ the common reflection takes the resulting pair to the reversed pair at base origin $-h$. The signed vacuum is invariant. At a fixed field the two reflected Dirac determinants agree for every mass by unitary equivalence. Their oriented Pfaffian polynomials have equal squares and the same leading coefficient, hence agree including their signs.

**Exact variance identity.** Use $c_1,c_2$ for the spin difference and spin sum of all four full-current entries, and $\delta_t$ for the later minus earlier reading divided by two. At each spin the electric-sink slope of $EE+EB$ obeys the scalar identity
$$
 2\delta_t(EE+EB)
 =\delta_t(EE+EB+BE+BB)+\delta_t(EE-BB)+\delta_t(EB-BE).
$$
The blade pairs here denote the real parts of the indicated readings. The first two terms on the right are even under the common reflection. The last is odd. In the notation of the [native current equations (10), (12), (22)][original], $s_1=\delta_t c_2-2\tau_1$ and $s_2=\delta_t c_1-2\tau_2$, with $\tau_1,\tau_2$ the spin sum and spin difference of the electric-sink slope. For two independent histories average both orders of $s_2\tau_1-s_1\tau_2$. The terms quadratic in $\tau$ cancel. The products of $\delta_t c_1$ and $\delta_t c_2$ from the full slope also cancel between the two orders. With $G=-\delta_t c_2$, $A=\delta_t c_1$, the surviving even term is precisely
$$
 \tfrac12\big[G\,\delta_t(C_1^E-C_1^B)+A\,\delta_t(C_2^E-C_2^B)\big],
$$
with the two orders still averaged. $C_1^Y,C_2^Y$ are the spin difference and spin sum of the $YY$ reading. The odd remainder is the same expression with the respective spin difference and spin sum of $EB-BE$ in place of the diagonal differences.

Under the product of two normalized pure Wilson gauge probabilities, multiply each single-history reading by its own signed Pfaffian and divide by the pure-gauge mean Pfaffian to express $P/Z_N^2$. Denote the resulting real pair reading by $K$ and its even part by $K_{\rm diag}$. At a singular matrix the Pfaffian times the marked contraction is its continuous two-fermion cofactor polynomial. At fixed cutoff all such weighted readings are bounded on the compact link space. The simultaneous reflection preserves product measure and
$$
 K_{\rm diag}=\tfrac12\big[K+K\circ(\theta,\theta)\big],
 \qquad
 \operatorname{Var}(K)-\operatorname{Var}(K_{\rm diag})
 =\mathbb E[(K-K_{\rm diag})^2].
$$
The cross term integrates to zero by parity. Under independent absolute-Pfaffian sampling, multiplying by the two measured signs and the common normalization gives the same reflection average. The absolute first moment is finite by the cofactor identity. Jensen's inequality contracts convex loss whenever its expectation exists. A variance statement in that sampling law requires a finite second moment. With both clocks at source zero, their individual midpoint reflections differ; the common-involution argument above uses the translated later source.

**Pfaffian signs and solve errors on the reported fields.** For momentum $p$ in the free Wilson symbol, put $x_\mu=1-\cos p_\mu$. At $m=-1/2$ its squared singular value is exactly
$$
 (\textstyle\sum_{\mu\;\mathrm{directions}}x_\mu-1/2)^2+
 \sum_{\mu\;\mathrm{directions}}(2x_\mu-x_\mu^2)
 =\tfrac14+\sum_{\mu\;\mathrm{directions}}x_\mu+
 2\sum_{\mu<\nu\;\mathrm{direction\ pairs}}x_\mu x_\nu .
$$
For a normalized link quaternion $q$, the distance in operator norm from its adjoint rotation to the identity is $2|\operatorname{Im}q|$. In each direction the forward and backward shift differences act in orthogonal spin projector subspaces, so one direction costs its maximum link rotation. The interacting singular floor is at least $1/2$ minus the sum of these four maxima. Replace each quaternion by its representative with nonnegative real part, which retains its adjoint rotation. Decreasing each principal angle to zero keeps this bound along the entire path. At the free field the antiperiodic temporal momentum either has nonzero sine or equals $\pi$, in which case the real Wilson term is at least $2+m$ for $m>-1$. The free mass path to positive mass and then the fixed-mass link path fix the oriented Pfaffian sign. The interval postpass evaluates every normalized link and certifies the residuals of all four full and four electric columns.

**Measurements.** Start each independent HiRep trajectory at the unit field, with temporal antiperiodicity, spatial periodicity, one adjoint RHMC monomial of exponent $-1/4$ on $D^\dagger D$, mass $-1/2$, trajectory length $1/100$, two inner and two outer steps. Use bare stiffness $4\log N$ and the identical valence mass in the [reader](heavy_ward_hirep.cpp). Each of the six trajectories was accepted. The input, diagnostics, field digests, original six projected real row entries and all 24 complex plane entries per origin are in the [compressed receipt](heavy_ward_reflection.json.xz). The sign of every measured Pfaffian is positive. The certified singular floor exceeds $212/1000$ at $N=12$ and $173/1000$ at $N=36$.

The table lists the mean over distinct seed pairs with both orders. All intervals include the arithmetic and solver errors on the saved normalized-link fields. The entries are divided field readings with the observed signs, in the normalization sampled under absolute-Pfaffian reweighting before division by the squared mean sign. The latter factor is positive and has not been measured in equilibrium.

| $N$ | Placement | Pairs | Factor | Original numerator | Diagonal term | Odd correction |
|---:|---|---:|---:|---:|---:|---:|
| 12 | Fixed source | 6 | $10^{22}$ | [62018981,62019226] | [87291113,87291173] | [−25272062,−25272018] |
| 12 | Common midpoint | 6 | $10^{22}$ | [54253167,54253360] | [65132461,65132516] | [−10879245,−10879205] |
| 36 | Fixed source | 1 | $10^{26}$ | [−3048,−2652] | [−3078,−2956] | [142,193] |
| 36 | Common midpoint | 1 | $10^{26}$ | [10220,10565] | [11419,11526] | [−1103,−1057] |

The $N=36$ aligned correction is strictly negative at this regular pair. The product of the two Pfaffians there is strictly positive. Continuity makes the cofactor correction nonzero on an open neighborhood, which has positive product Wilson probability at every finite positive stiffness. Hence the variance reduction for the pure-gauge cofactor estimator is **strict at $N=36$**. The fixed-source and common-midpoint estimates of the physical sign have opposite signs on the same two short histories. They start at the unit field; equilibrium bias, the unrestricted signed numerator and the all-cutoff B08 bound remain open.

**Replay.** Run `python3 -IB check_heavy_ward_reflection.py` from this directory. The checker compares the complete original rows against the electric/magnetic reconstruction on each history, checks the two-clock decomposition and tests the complex reflection on explicitly reflected configurations. At $N=12$ it also compares the original iterative solver with an independent Fourier iteration. The latter applies the free antiperiodic inverse to the true residual, then rechecks the original interacting stencil. Its error iteration in the Euclidean norm has contraction factor bounded by twice the sum of the four rotation maxima. The final enclosure always uses the original interval postpass.

To rebuild the reader, set `CXX` to an OpenMP C++17 compiler and run `python3 -IB build_heavy_ward.py BUILD --fftw FFTW_PREFIX` with a new build directory. Omitting `--fftw` builds the pinned BiCGStab version. Run `BUILD/ward HIREP_ARCHIVE N ORIGIN`. The November [QCD Gaussian density][gaussian] supplies the Dirac reference. The native Pfaffian orientation and the measured signs above use the one-Majorana calculation. The sea generator was [HiRep 57bac424][hirep] configured for SU(2), adjoint, Wilson, even–odd preconditioning and temporal antiperiodicity. The saved input files specify the seeds and all three mass slots. The physical read used FFTW 3.3.11 and GNU C++ 15.1 with floating-point contraction disabled.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f6d898915a7e18adc9f50bd08dd5c000dba96db1
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L69
[original]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md
[contrast]: ../ward_mass/WARD_ELECTRIC_MAGNETIC_CLOCK_CONTRAST.md
[planes]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/projected_planes.hpp
[gaussian]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L78-L86
[hirep]: https://github.com/claudiopica/HiRep/tree/57bac424dec078bbccb0d3eeb7e32a027d023685
