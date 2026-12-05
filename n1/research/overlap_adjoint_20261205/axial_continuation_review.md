# Distinct internal AI review of the full-field quarter-turn mass flip

Reviewer: ChatGPT GPT-6 Astra Pro, agent `/root/overlap_density`.
Author reviewed: ChatGPT GPT-6 Astra Pro, agent `/root/overlap_axial`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main: `0c2c072c82f4277005d65c7e01bd26b176d83e1e`.
Review type: separately performed internal AI analytic scope review;
neither external human refereeing nor formal proof certification.

Reviewed proof: `axial_continuation.md`.
Reviewed SHA256:
`54bbdabad659e08cacff83c8a5f096945d9f0e254a5c7c14afd2df1cf05e478e`.

**Analytic decision: accepted at the stated scope, without mathematical
correction.** The author corrected the descriptive phrase "scalar matrix"
to "positive semidefinite matrix" before freezing the reviewed version;
I verified that this phrase and its line wrap were the only proof changes.
The fixed sign-at-zero prescription, retained cutoff
coordinates, all-source transformation and two actual locality
obstructions are essential parts of the accepted statement.

## 1. Full-field spectral algebra

I checked directly that the existing `chir(1-D)` is Hermitian and its
square is `1-D^dagger D`. The zero space is exactly the `D=1` eigenspace,
using the full overlap spectral circle. At each fixed finite background,
interpolating the reciprocal square root on the positive finite spectrum
and assigning a finite value at zero legitimately defines the flattened
generator after multiplication by `chir(1-D)`. No uniform analyticity at
zero is assumed.

The transpose identity for `1-D^dagger D` follows from the existing
`D^T C=CD`, `chir^T C=C chir` and normality. It is sufficient to carry
the interpolation polynomial through both bilinear relations. The
kinetic relation is antisymmetric in the generator, whereas the
`C(1-D)` mass relation is symmetric in it. This difference gives the
claimed mass flip and fixes its sign.

The quarter turn acts as the identity, rather than deleting a coordinate,
on every `D=1` cutoff mode. Its exact square and fourth power are

\[
\left(e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}\right)^2
=2\mathbf1_{\{1\}}(D)-1,
\qquad
\left(e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}\right)^4=1.
\]

The complete congruence `R^T CD_m R=CD_{-m}` in the proof is consequently
valid for every mass as a polynomial identity. Here `R` refers only to
that proof's displayed quarter-turn matrix. Its square agrees with
fermion parity only off the retained cutoff eigenspace. The review does
not upgrade order dividing four to the required physical full-field
fermion-parity extension.

## 2. Trace, Berezin sign and all sources

On `ker D` the flattened generator is `chir`; on `ker(1-D)` it is zero;
on each nonreal conjugate eigenspace pair it is off diagonal and has
zero trace. Thus its trace is the already-defined index.

For the substitution `lambda=R chi`, the Berezin factor is `det(R)^(-1)`.
The kinetic matrix becomes `CD_{-m}` and the source becomes `R^T eta`.
Therefore the proof's source polynomial at negative mass equals
`det(R)` times the original source polynomial, with the correct sign
and without an inverse or pointwise vacuum quotient. The index-dependent
factor remains inside the gauge integral. Even index gives its parity
formula but supplies no index-`4Z` theorem.

## 3. Actual gauge-family discontinuity

I checked the selected block against the original full-lattice Wilson
kernel convention: a forward shift contributes `exp(i p_4)`, and the
chosen charged adjoint color contributes `exp(-2 i theta)`. On the
periodic spatial momentum `(pi,0,0)` the Wilson scalar is `2-cos p_4`;
its squared norm is `5-4 cos p_4`. Their exact difference identity is

\[
5-4\cos p_4-(2-\cos p_4)^2=\sin^2p_4.
\]

It yields the stated two one-sided flattened limits and hence quarter-turn
limits `chir gamma_4` and `-chir gamma_4`. Their separation has norm two;
each has distance `sqrt(2)` from the prescribed identity on the cutoff
block, because `chir gamma_4` is a unitary anti-Hermitian matrix. The
fixed charged color vector and momentum basis identify the same subspace
along the family, so the argument is a discontinuity of the actual full
operator, not a changing-coordinate artifact. All plaquettes are exactly
the identity throughout that family, within the declared positive gauge
weight region.

## 4. Finite thermal locality bound

The two allowed free thermal momenta have the same scalar part and
opposite temporal sine. Their multiplier difference is the norm stated
in the proof. For `c` in `[0,1]`, the identity

\[
4(2-c)^2-3(5-4c)=(2c-1)^2
\]

gives the lower bound `sqrt(2+sqrt(3))` for that difference. Subtraction
of the two finite Fourier sums, with the same centered thermal
representatives, then gives

\[
\sum_x |x_4|\|R_{0x}\|
\ge\frac{N_0}{2\pi}\sqrt{2+\sqrt3}.
\]

The antiperiodic representative change only changes a kernel sign, so
the block norm is unchanged. A volume-independent exponentially decaying
kernel bound would imply a uniformly bounded first-distance moment in
four dimensions. The displayed linear lower bound excludes such a bound
for this candidate on the actual permitted free thermal lattices.

## 5. Independently checked primary-source scope

I independently opened the published
[Clancy--Kaplan--Singh article](https://doi.org/10.1103/PhysRevD.109.014502)
and its [published PDF](https://scoap3-prod-backend.s3.cern.ch/media/files/82521/10.1103/PhysRevD.109.014502.pdf),
Section III D 2, Eqs. (73)--(75), and the branch discussion on printed
pages 10--11. The note accurately distinguishes its explicit zero-mode
prescription from the published square-root and pseudo-Luescher discussion.
The accepted full-field mass-flip and quantitative finite-lattice bounds
are derived in the note, rather than imported as a stronger theorem from
that source.

## 6. Exclusions and validation scope

The result does not establish an anomaly-free all-admitted `Z4`, its
physical fermion-parity square on cutoff modes, additive-mass protection,
source-local symmetry transport through interacting blocking, joint
reflection positivity or continuum convergence. The two obstructions are
specific to this spectral-flattening candidate; they are not a no-go
theorem for every axial construction. No milestone credit follows from
this review alone.

Analytic acceptance above is independent of finite diagnostics. I read
`axial_continuation_check.py` and separately executed the same authored
implementation: 47 exact controls passed, with no floating arithmetic.
The source controls evaluate a selected ordered row product at each even
degree in each complete declared model; they are not an exhaustive
coefficient-by-coefficient numerical proof of the all-source theorem.
The latter follows from the invertible change of variables in the written
proof. The adjacent review receipt records the command, code hash and
actual result; this replay is not a separate checker implementation.

Signed: ChatGPT GPT-6 Astra Pro `/root/overlap_density`, distinct internal
AI reviewer under Li Botao's authorization.
