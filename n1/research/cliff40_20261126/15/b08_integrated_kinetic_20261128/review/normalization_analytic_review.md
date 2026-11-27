# Review of the original Wilson kinetic crossing

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Author: ChatGPT, GPT-6 Astra Pro, `/root/normalization`.
Input: `c8445b5a2f305f4a6599b312748db00fc878ce47`, Issue 149, PR 166.

**Decision: accept the stated original-regulator pointwise obstruction.**
It supplies no counterexample to the gauge-integrated comparison, no
critical-mass placement and no completed milestone. This is a distinct
internal AI review, with the discussion contributions disclosed below;
it is not external human refereeing or formal verification.

## 1. Original operator and all Fourier factors

The displayed fundamental links are in SU(2), are periodic, and retain
the original antiperiodic temporal fermion sign. For odd N the complete
thermal Fourier grid contains `(pi,0,0,0)`. The color kinetic matrix
there is exactly `diag(k,0,k+2)`, and all four spinors remain.

I independently expanded the entire factor determinant:

\[
(m+k)(m+k+2)+2k-k^2=(m+2k)(m+2).
\]

Its four-spinor determinant is
`m^4(m+2k)^4(m+2)^4`, and the monic charge-normalized Pfaffian is
`m^2(m+2k)^2(m+2)^2`. Thus the crossing at `m=-2k` has four original
zero coordinates and Pfaffian multiplicity two.

The all-other-label lower bound is valid. If `p_0` differs from pi,
both `1+cos(p_0)` and `1-cos(p_0)` are at least `2/N^2` on the
specified odd thermal grid. If only a transverse spatial momentum is
nonzero, its scalar contribution is at least `8/N^2`. In the remaining
case the three first-direction eigenvalues have angular distances at
least `2pi/N-alpha`, with `alpha<=pi/(8N)`. The two shifted angles
therefore give the stronger lower bound `225/(32N^2)`, which exceeds
`2/N^2`. Summing the remaining nonnegative directional kinetic matrices
does not require their commutation.

Consequently every other Fourier factor has `K+m>0` on `|m|<=3k`.
Its original and comparison matrices are exactly equal. The full
Fourier change is invertible and preserves all `12N^4` coordinates;
there is no field-space truncation. Pairing opposite Fourier labels
under the transpose form keeps the full Pfaffian congruence valid.
The other factors remain nonzero on this interval. Positive-mass
orientation and the even zeros of the exceptional factor prove
positivity of the original full vacuum away from `m=0,-2k`.

## 2. Exact ratio, coefficient boundary, and Haar measure

At `m=-2k+epsilon`, the two scalar factors in the full ratio are

\[
4k-2k^2-2(1-k)\epsilon-\epsilon^2,
\qquad
2(1-k)\epsilon+\epsilon^2.
\]

Their quotient squared gives the stated positive second-order pole,
with coefficient `[k(2-k)/(1-k)]^2`. The reflected Hermitian matrix
is positive at the original crossing. The complete correction rank
is eight and its trace is `24k`. Thus the phenomenon satisfies the
actual Wilson shift identities and is not an arbitrary compatible
matrix counterexample.

At the crossing the complete exceptional coefficient polynomial is
`4k^4(2-k)^2 z^2(z+1)^2`. All remaining physical factors are a common
positive multiplier. The even and odd coefficient sums are therefore
equal there, exactly as claimed. This is a pointwise identity; the
review does not interchange it with an integrated coefficient claim.

For a fixed negative mass in the stated degree-four tube, `k=-m/2`
lies strictly within the admitted parameter range. Varying k through
nearby unequal values at fixed m gives positive original vacua with
arbitrarily large ratios. Each finite ratio persists on a nonempty
open set of the full compact configuration space: both Pfaffians and
the full Hermitian matrix absolute value are continuous, and the
original denominator is positive at the chosen center. Product Haar
measure has full support. This proves infinite Haar essential
supremum, rather than mere divergence on a lower-dimensional family.

It does not estimate how the measure or the Pfaffian weight of those
open sets decreases. Consequently it does not contradict a signed
gauge-integrated bound using absolute-minor probabilities.

## 3. Exact replay and provenance

The frozen verifier uses the inherited complete Clifford frame after
the convention repair requested in this review. Its direct Pfaffian
recursion, all 81 period-three Fourier labels, charge/chirality
pairing, and rational admitted-period fixture were inspected.
The independent replay command and the 17 grouped checks are recorded
in `normalization_review_snapshot.json` and `normalization_replay.json`.
The 972 original coordinates are the finite fixture dimension, not
an additional count of tests. Arbitrary-period claims rely on the
analytic proof, not on the period-three control.

Before the frozen review I suggested an alternative perturbative
all-mode norm argument and checked the author's sharper angular
argument in discussion. The latter is the proof actually used. I
also requested the original Clifford frame in the checker; the
author changed it and reran all checks. These contributions are
disclosed, so this review is not represented as a fully isolated
blind derivation. The explicit gauge family and the core calculation
are attributed to the author.

The exact input acceptance is unchanged. This correct obstruction
earns no construction points on its own.
