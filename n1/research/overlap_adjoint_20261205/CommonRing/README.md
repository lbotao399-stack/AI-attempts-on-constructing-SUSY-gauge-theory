# One scalar in the curl identity, the periodic comparison and the selected vacuum

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · U13, U15–U18 · 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
Input [271f780f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/271f780fd37e5bae1896cb101c37be3ff3263f06).
The intended application uses the fitted massless adjoint SU(2) half-overlap,
four antiperiodic spin axes, periodic links, the original source units and
signed denominator. The periodic marked comparison is auxiliary. Its
normalization never replaces the physical one.

[SelectedGap](SelectedGap.lean) proves a **conditional** statement.
For the original point reading of the selected scalar, the common
coefficient $\xi$ and the positive margin of [MarkedHistory](MarkedHistory.lean),
$$
 0 < \texttt{M.margin} \le \operatorname{Re}\xi
 = \big(\operatorname{Re}\langle\varphi\rangle\big)^2
   -\big(\operatorname{Im}\langle\varphi\rangle\big)^2,
 \qquad \langle\varphi\rangle^2=\xi .
$$
The theorem also gives both original odd windows, the original D6 tensor
estimate and a single $d>0$ for which the spectral projection and joint
support of the supplied representation satisfy
$$
 \mathbf1_{[0,d]}(H)v=\langle\Omega,v\rangle\Omega,\qquad
 p=0\quad\text{or}\quad p^0\ge0,\quad (p^0)^2-|\mathbf p|^2\ge d^2 .
$$
Here $H$ is the energy, $\Omega$ the normalized supersymmetric vacuum and
$p$ the joint momentum. The range is the vacuum line. The theorem gives
no numerical value of $d$. Its inputs below still have to be constructed.

## 1. The current and its scalar

The source is Kai Xu [v2](https://arxiv.org/abs/2612.20720v2) (4.4), (4.6),
Appendices A–E and the original [window proof](../overlap_original_reference_dec29.md).
For the common-field derivations use Claude Opus 5.6 under Li Botao,
[Curl](../overlap_curl_identity_dec27.md) at
[9c48adef](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9c48adefb347217b48e7ca604b5084b44ad3cea4),
blob `f37f07a161c5b09b9a96e44e9a544a7c2a681d17`, and
[Ring](../overlap_chiral_ring_relation_dec27.md), blob
`4629843c811d36c8e112872260f01e1b62331204`.

Use Curl's $q=\bar{\mathsf Q}_-$, $q'=\bar{\mathsf Q}_+$,
$p_i=\partial_{i+}$ and $d_i=\partial_{i-}$.
The dotted slots in Lean are 1 and 0, respectively.
For the trace coefficient $c_X$ and mixed coefficient $\mathfrak c$,
[ThinCurrent](ThinCurrent.lean) gives
$$
 qJ_{i+}-q'J_{i-}=c_X\mathsf Q_i\varphi,
 \qquad q\left(-\frac{q'J_{i+}}{c_X\mathfrak c}\right)=p_i\varphi.
$$
Let $\chi$ be Curl's highest vector of weight $3/2$ and $B=q'\chi$.
Suppose $qB=0$. Then
$$
 q\mathsf Q_iB=\mathfrak c\,d_i B,\qquad
 q\mathsf Q_1\mathsf Q_2B
 =\mathfrak c(d_1\mathsf Q_2 B-d_2\mathsf Q_1 B).
$$
[ThinRead](ThinRead.lean) applies the two graded Ward rules and
integration by parts to Curl (10). For the moment $\mathcal A_m$
with $k$ derivatives on the centre test $g$, subtract the varied
external word evaluated on $\mathcal U_{m+1}$ from
$\mathcal A_{m+1}(p_i^{k+1}g)$ to obtain
$(m+1)\mathcal A_m(p_i^kg)$. Thus, in Curl's insertion convention,
$$
 \mathcal A_0(g)=\tfrac12\mathcal A_2(p_i^2g)
     +q\left(\mathcal U_1(g)+\tfrac12\mathcal U_2(p_ig)\right).
$$
[ThinWard](ThinWard.lean) needs four tested errors bounded by
$C M^{-91/100}$, with $M$ the scale of Curl §5 and $C$ allowed to
depend on the word. Multiplication by $M^{6/100}$ leaves
$C M^{-85/100}$. The limiting tests separate a finite-dimensional space.
The weight-two projection of the charge term vanishes under $qB=0$
by multiplicity one and equivariance.

For the normalized angular measure in [SphereKernel](SphereKernel.lean)
the kernel equals $-2\overline{z_i}$. Its constant and antiholomorphic
moments vanish. Its holomorphic moment is $-1$ on the diagonal and
zero off it. The cutoff derivative integrates to $-1$.
The two spinors $(1,0)$ and $(1,1)$ in [CurlMode](CurlMode.lean)
give the negative of the nonzero Wick coefficient.
[ThinSignal](ThinSignal.lean) uses one convergent moving detector and
the inverse bounds of Curl (16)–(18). The lower power after scaling is
$$
 \frac6{100}+1+\frac12-\frac2{100}-\frac{102}{100}-\frac{52}{100}=0.
$$
This contradicts the projected decay. For the right lowering
operator $\Sigma_-$, the highest vector $E=3q\chi-q'\Sigma_-\chi$
satisfies $q'E=-3qB\ne0$. By the weight-one multiplicity,
[ThinShell](ThinShell.lean) finds a unique multiple of $B$ whose
$q$-image is $q'R^-$, with $R^-$ in Curl's order.
[RegisteredCurl](RegisteredCurl.lean) reverses that order for Xu,
retaining $-1/(2c_X)$ on the reversed difference. The common map
[ThinAction](ThinAction.lean) intertwines both actions with one
factor $r$, with $r^2=\mathfrak c\,\texttt{descentPhase}^2/2$.

## 2. The primitive before choosing a vacuum

[CommonRead](CommonRead.lean) uses the same $q$, $\varphi$, unit
and preimages. Nilpotency on these preimages and injectivity of the
output inclusion give the complex relation. The
[rank proof](../../mass_gap_u1_actual_full_ring_energy_source_20261229/NativeRingNeutralRank947.lean)
then identifies the neutral kernel with the image, subject to
the free and interacting rank data in [NeutralShell](NeutralShell.lean).
[RawPair](RawPair.lean) compares both expansions on the very same
unvaried words. The varied words give closedness at each orientation.
[BeforeSector](BeforeSector.lean) first takes one scalar finite
part on radial coefficients and then integrates the resulting finite
linear map against the normalized rotation law. This does not require
a uniform angular majorant for the radial errors.

[MeasuredColumns](MeasuredColumns.lean) compares the two finite lists
under moving separated probes. Their limiting forms must separate.
The coefficient vectors can diverge. Restriction to the finite joint
span gives convergence of the difference against every fixed linear
form. If the common primitive is $y$, the label for its lift is
$r\,\texttt{T.send}(\texttt{C.pre}(y))$.
[TagRing](TagRing.lean) removes the original descent phase once on
the odd label. Every extension of the ordinary radial limit therefore
gives a collision differing from $\xi$ times the unit by a variation.

[OrdinaryLimit](OrdinaryLimit.lean) proves the converse needed here.
If all extensions give the same scalar on a function, add to any
extension an arbitrary linear functional on the quotient by the
convergent functions. These functionals separate the quotient.
The class of the function is zero, so its ordinary limit exists.
In particular the scalar reading against any functional annihilating
the odd image has an ordinary limit.

## 3. Measuring the square

[VacuumProbes](VacuumProbes.lean) proves that a finite combination of
separated probes reproduces the vacuum on the finitely many scalar
Wilson columns. Indeed the common kernel of the pulled-back probes
is contained in the kernel of the pulled-back vacuum functional.
In the finite coefficient space this implies membership in their span.
Every such fixed combination has angular mean tending to $\xi$ by
§2 and the weak scalar remainder.

[ChiralCut](ChiralCut.lean) proves factorization for two independent
nonnegative cuts and every intervening bounded spectral symbol with
value one at zero. The proof uses the smooth-core Ward identities,
vacuum uniqueness and compact tests. [CutSamples](CutSamples.lean)
identifies **each** finite cut with the literal physical point field.
For each $\varepsilon>0$ one calibrated combination may be chosen.
Assume that for arbitrarily large radial time its angular measurement
is within $\varepsilon$ of such a two-cut matrix element. The cutoffs
and symbol may depend on the time. If the distance between $\xi$ and
$\langle\varphi\rangle^2$ is positive, choose half that distance for
$\varepsilon$. The triangle inequality gives a strict contradiction.

An alternative sufficient input is the identification of the empty
word with the [positive-time product](HeatPair.lean) on the two open
time hemispheres. [Equator](Equator.lean) fills the remaining directions
by continuity, and `cut_samples_of_empty` supplies the comparison.
Neither comparison is proved here for the lattice sequence.

## 4. The periodic denominator and the original stress

[MarkedHistory](MarkedHistory.lean) assumes one fixed positive roster
and a common raw marked and vacuum history for cofinally large periods
and cutoffs in the indicated order. On the open flat patch the vacuum
floor is positive. The two compensated bounds use the same exponent $u$.
For the original denominator $Z$ of that auxiliary history, the marked
numerators $N_i$, the roster lower bound $b$ and the vacuum ceiling $C$,
$$
 0<\text{floor}\le e^{-u}Z\le C,\qquad
 b\le\sum_{\substack{i\in I\\\mathrm{roster}}}e^{-u}N_i,\qquad
 \frac bC\le\sum_{\substack{i\in I\\\mathrm{roster}}}\frac{N_i}{Z}.
$$
The fixed space of moving representatives and centered rows in
[PeriodicRows](PeriodicRows.lean) makes the limiting functional vanish
on the common image. [Undivided](Undivided.lean) only needs the upper
comparison [RosterComparison](FixedRoster.lean) of the summed marked
numerator with the undivided scalar and centered measurements. For each
fixed rotation and each tolerance this comparison is required at all
sufficiently large radial times, along cofinal periods and then cofinal
cutoffs. The null-row and fixed-measurement limits retain cutoff before
period. No commutation of limits is used.

[RayBound](RayBound.lean) removes the dependence on the rotation.
If the strict lower bound exceeded the rotation average, subtract the
average and divide the nonzero component transverse to the common kernel
by its norm. A cluster point would be nonnegative on every rotation and
have integral zero. [HaarSign](HaarSign.lean) uses finitely many left
translates spanning the matrix readings to turn almost-everywhere
vanishing into vanishing everywhere. This contradicts unit norm in
the complement. The nonnegative total weight $W$ of the marked profiles
must therefore be positive and $b/(CW)\le\operatorname{Re}\xi$.
The result does not supply the common histories, their matching or the
one-sided estimate.

The [registry](../../mass_gap_u18_actual_selected_E4_application_dec29/ActualCommonRNU18Registry.lean)
already includes spectral, charge, covariance, locality, density and
ground-word data. [BandWard](BandWard.lean) reads the two charge
identities on the origin blocks of the unit spectral bands.
[OriginLinear](OriginLinear.lean) and [RegisteredStar](RegisteredStar.lean)
recover linear smearing, parity splitting and semilinear conjugation.
[RegisteredAnchors](RegisteredAnchors.lean) constructs the compact
Ferrara–Zumino multiplet using these readings, the common scalar,
the current reality check and the measured unit. The equality
`T.send C.one = R.one` is required.

[CurrentStress](CurrentStress.lean) solves all ten components with the
metric trace subtraction and $\kappa=2$. [RegisteredStress](RegisteredStress.lean)
then obtains conservation from the multiplet. The remaining
[wordStress](WordStress.lean) test concerns one fixed time profile
for each compact local probe, each component and each pair of words in
the countable dense list. It asks for arbitrarily large radii giving
arbitrarily small scalar error, with no common choice of radius.
Conservation and locality make that reading constant past the wall.
Adjointness and density extend the equality to all smooth vectors.
[FullStressWard](FullStressWard.lean) changes the profile and the wall.

## 5. Scope and replay

The registry, common complex and spin multiplicities, anomaly and
action, separated integrations by parts, free matching, short-distance
bounds, [angular packet](AngularReference.lean) including the ordered
weak expansions and surface estimates, Lorentz and cap data,
column comparison, vacuum comparison, stress test and marked estimates
are inputs. Matching them on **one** selected original lattice sequence
is open. In particular the abstract filters alone do not identify such
a sequence. No U1 atom, official score or construction grade is changed.

The [driver](verify.py) needs a full Git checkout containing
`89caeff8a0edae4f752cef3e6a947e020567005c`. It reads only the historical
D4 driver and source list from that revision. The OddShell driver
checks their hashes. The 2,001-module OddShell plan remains
`06e8a442490401f3f6baa2e1a17d6da39236ce48d1faa31879ce9bfeb7c228dd`.
All project Lean sources are read from the checkout. The 393
[supplemental records](supplement.json) include the original neutral
rank source and three local proofs filling absent imports for
[the graph test](XuGap/ActualDiagonalPointGraphTest.lean),
[single bands](XuGap/ActualDiagonalPointSingleBand.lean) and
[the terminal patch](XuGap/NativeGWActualPairTerminalPatch947.lean).
Their consumers are unchanged.

With Lean 4.19.0 commit `6caaee842e94` and only the built libraries
of the [pinned packages](../../mass_gap_formal_20261227/lake-manifest.json)
in `LEAN_PATH`, use a new output directory from the repository root.

```sh
python3 -I -B -W error n1/research/overlap_adjoint_20261205/CommonRing/verify.py \
  --out "$scratch/common" --jobs 2
```

The staged input plan has 2,477 modules and 9,102 expected reports,
SHA-256 `1b38b5cabd8770719254ad7e2d8613463d6ebe723c9d70fd7d6a86d8c0cbe128`.
Adding `--sources-only` checks the plan alone. The full command runs
`lean -j1 --trust=0` for every project module and checks 268 reports
through the single import `CommonRing.SelectedGap`. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The Lean distribution
and prebuilt external packages remain trusted inputs.
