# Chiral moments in a mixed vacuum

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and checks.
The ambient [GoT](../gap_of_theory_20261227/README.md) theory is by Hope7Happiness and Claude Opus 5.6.
The source is [Schedule and sectors, Theorem 4(b), equation (6)](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L129-L151)
and [the proof in §5](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md#L425-L455),
blob 6796a9758621aeedf3eb7ae0f3dc992f681d19de.

## What is proved

[ChiralValues.construct](ChVEnd.lean) constructs the full invariant projection $E$,
the linear map of bounded field values $z$, the joint spectral calculus and its
action on smooth vectors. The theorem includes all finite words. For chiral
labels, [ChiralValues.realtime](ChVReal.lean) gives the identity
$$
 E \varphi_{V_1}(h_1)\cdots\varphi_{V_n}(h_n)E
     = \left(\prod_i\int h_i\right) z_{V_1}\cdots z_{V_n} E
$$
for arbitrary Schwartz tests, including tests with overlapping support.
[ChiralValues.spectral](ChVSpectral.lean) permits an arbitrary bounded Borel
function of energy and momentum after each insertion. The right hand side
acquires the product of the symbols at zero.

[ChiralValues.heat_semigroup](ChVHeat.lean) reads the Euclidean propagation
$e^{-tH}$ from the joint spectral measure for $t\geq 0$. It proves the
contraction law, multiplication law and diagonal Laplace transform.
[ChiralValues.ordered_product](ChVOrdered.lean) sorts Euclidean points by time,
inserts the heat operator for each successive time gap and expands the fields
into even and odd components with the sign of each odd crossing. Every term
containing an odd component drops out. For normalized tests the compression
is exactly the product of the $z$ operators at every smoothing scale.

[ChiralValues.points](ChVReconstruction.lean) gives existence and the value of
the resulting continuous noncoincident scalar kernel for arbitrary translation-invariant vectors
$w,v$ (both in the range of $E$). [Reconstructs](ChVPoints.lean) specifies this precisely. At strictly
different times the kernel must be a limit of those ordered matrix elements
with normalized four-dimensional tests shrinking to the spatial points on
the real time-zero plane. The proof works for every such sequence.
[Small time perturbations](ChVCollisions.lean) and continuity off the diagonals
then fix the value at equal times for distinct points. The result is
$\langle w,z_{V_1}\cdots z_{V_n}v\rangle$. The same assertion applies to
externally supplied Schwinger functions satisfying this reconstruction rule.
No identification of contact terms is made.

[ChiralValues.fibers](ChVDisintegration.lean) gives both formulas of (6) under
the explicit [sector representation inputs](ChVFibers.lean). In diagonal
coordinates $J$, the vacuum is the constant one and $z_V$ acts by multiplication
by $\phi_V$. Coordinates of fixed vectors are integrable, and vectors $w_A$
represent integration on every measurable set $A$, with $w_\Lambda=\Omega$.
For the fiber statement the candidate functions must be integrable at each
configuration, continuous off the diagonals almost everywhere, and reconstruct
the matrix elements with $w_A$ after integration over $A$. The [moment identity](ChVCoordinates.lean)
holds on every measurable set. [A countable dense set](ChVAe.lean) makes the
exceptional null set independent of the points for each finite label tuple.

## Inputs and argument

[Seed](../overlap_mixed_weak_forms_20261230/AmClaim.lean) supplies forward
spectrum, a translation-invariant cyclic vacuum, field adjoints and translation
covariance. The remaining hypotheses are graded locality and parity covariance,
the [diagonal charge data](../overlap_sector_operators_20261230/QlData.lean) with compact variations, nonzero charge
normalization, the [polynomial energy bound](VaClaim.lean) and the spin sign for
the undotted charge at the central element $-1$. [ChiralValues.spin](ChVEnd.lean)
derives this sign from spinor covariance at that element alone.
[ChiralValues.homogeneous](ChVReal.lean) also gives a real-time version without
the grading or spin hypotheses if each label and its parity transform are chiral.

[Translation averaging and convolution](ChVDense.lean) extend the compact
variations to the [full Schwartz space](ChVSchwartz.lean).
Moving a charge onto a compact local bra proves
[translation stability](ChVShift.lean) of the dotted kernel.
The [two diagonal anticommutators](ChVTrace.lean) annihilate the time
derivative between opposite chiralities. [Time translation to infinity](ChVProjection.lean)
then inserts $E$ by weak mixing. [Polarization and Fourier uniqueness](ChVBorel.lean)
extend the kernel argument to [all spectral multipliers](ChVRead.lean).
The argument assumes neither vacuum uniqueness nor faithful labels, a gap,
off-diagonal anticommutators or full SYM. Construction of the physical theory,
verification of an external Euclidean reconstruction and construction of
the sector representation remain separate. No score change is asserted.

## Module checks

Lean 4.19.0 checked the 27 modules at trust level zero. [All 97 declarations](declarations.tsv)
reported only propext, Classical.choice and Quot.sound. There are 61 theorems,
34 definitions and two structures. The independent statement modules are
[ChVClaim](ChVClaim.lean), [ChVSymbols](ChVSymbols.lean), [ChVPoints](ChVPoints.lean),
[ChVFibers](ChVFibers.lean) and [ChVTarget](ChVTarget.lean). The entry is
[ChVEnd](ChVEnd.lean). Kernel replay is a separate check.
