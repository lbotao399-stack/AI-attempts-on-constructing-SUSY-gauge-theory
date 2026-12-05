# Distinct internal AI review of the Majorana measure and marked-locality proofs

Reviewer: GPT-6 Astra Pro, `/root/overlap_verifier`.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai.
Author of `measure_and_chiral.md`: `/root/overlap_measure`.
Author of `marked_locality.md`: root calculation.

This is a separately attributed internal AI analytic review. It is not
external human refereeing, an independent model family, or Lean/kernel
verification. The reviewer authored `verify_overlap.py` and `flat_holonomy.md`;
this review does **not** count as a distinct review of those two files.
The reviewed analytic files and exact content hashes are recorded in
`measure_and_marked_review_receipt.json`.

## Decision

Accept the two named proofs at their explicitly stated finite-regulator and
operator-locality scope. No interacting massless source uniformity, complete
graded reflection positivity, all-sector index-divisibility theorem,
interacting renormalization trajectory, continuum limit, supersymmetry
restoration, or construction-score increment is accepted.

## 1. Global single-Majorana orientation and zero modes

I rederived the transpose and conjugation relations from the literal donor
matrices and the full adjoint reality relation. With
`C=spinJ^{-1}chir`, the relations `D_m^T C=C D_m` and
`overline(CD_m)=spinJ^T(CD_m)spinJ` give skewness and a real Pfaffian.
The second relation uses `det(spinJ)=1` on the complete field. It does not
postulate a choice of square root.

The coordinate permutation sign is `(-1)^18=1` per site, hence
`Pf(C)=(-1)^|Lambda|=1` for the stipulated even temporal extent. The positive
mass continuation compares every admitted background to `m=1` at that same
background. It therefore fixes signs in disconnected gauge components
without assuming they are connected. The singular-value bound is
`min(m,1)<=singular value(D_m)<=max(m,1)`, valid for every `m>0`.
Realness, continuity, and nonvanishing establish the strictly positive
Pfaffian; continuity establishes its nonnegative zero-mass limit.

The gauge-congruence paragraph added during review is necessary and correct:
the full finite gauge matrix is real orthogonal of determinant one, commutes
with `C`, and acts by the same congruence on the full action matrix. Thus
the fixed orientation and the complete source polynomial are gauge
consistent. No field or topological component is removed.

The kernel factorization is also correct. Normality identifies the
orthogonal complement with the image; `D^T C=CD` makes the two spaces
bilinearly orthogonal for `C`. Nondegeneracy of the full `C` makes both
restricted forms nondegenerate. The full change of basis then gives the
factor `m^(dim ker D/2)`. This is a calculation of the original integral,
not a separate reduced measure.

## 2. Source signs, actual normalization, and the massive bound

I checked the minor-permutation formula, its empty-minor value one, and its
odd-degree and repeated-coordinate consequences. These identities define
sources without division at zero Pfaffian. The positive-exponent convention
has two-field contraction `-(CD_m)^{-1}`; the displayed two-coordinate
check fixes this sign. The source-generating exponential with plus
`eta^T(CD_m)^{-1}eta/2` is consistent with that convention because source
and field variables anticommute.

The finite massless partition proof has the needed strictness: even temporal
extent makes the free antiperiodic `sin(p_4)` nonzero; the full free overlap
matrix is invertible. Its Pfaffian is positive. The declared gauge weight
and Pfaffian stay positive on an open neighborhood of the identity links,
which has positive Haar measure. Nonnegativity everywhere else then proves
the joint integral is strictly positive. This is a finite-volume statement;
the proof does not yield a useful lower margin as volume or cutoff grows.

The positive-mass normalized bound uses the original nonnegative measure
times its original Pfaffian as the averaging law. Each complete Wick term
costs at most `min(m,1)^(-k)` times the row norms, and exactly
`(2k-1)!!` terms occur. This cancels the same integrated vacuum factor before
estimating, so there is no hidden exponential volume loss. The resulting
explicit mass pole is retained. It cannot supply a massless C14 bound.

## 3. Axial law and the limits of mass protection

I expanded both massless and massive quadratic variations. The massless
expression vanishes by the donor's coefficient-two Ginsparg-Wilson identity.
For positive mass the correct order is
`2m C(1-D)chir(1-D)`. Commuting `chir` through either last factor would be
incorrect. This ordered formula is tested symbolically on a rational
eight-mode Ginsparg-Wilson example and numerically on the complete lattice.

For `T=exp[i alpha chir(1-D)]`, change of all Grassmann variables gives
`F(T^T eta)=det(T) F(eta)`. Therefore the source law and the Berezin Jacobian
in the proof have consistent opposite exponents. No zero-mode division is
used. Spectral pairing identifies the trace of the generator with the
chiral zero-mode index. The quaternionic structure proves each chiral
kernel dimension even, but it proves no divisibility by four. The file
keeps that missing assumption explicit.

The exact identity `[chir(1-D)]^2=1-D^dagger D` also matters: the symmetric
Majorana generator is not generally an involution. The proof correctly
declines to call its cutoff-wide exponential a literal order-four action.
The rational eight-mode control has generator square `16/25`, which tests
that qualification independently. This control is not asserted to be a
specific lattice gauge background.

## 4. All-order marked locality

I checked the complex-neighborhood estimates on the full operator:

\[
\frac8{2047}<\frac1{128},\qquad
\frac{511}{512}+\frac{26/128+1/16384}{256}
=\frac{4189441}{4194304}<\frac{1023}{1024}.
\]

The inverse backward hop is essential to holomorphy; replacing it by
coordinate conjugation would invalidate Cauchy's formula. The original
proof uses the inverse. The translation perturbation is a maximum block
norm, so the kernel perturbation is independent of the number of links.
The convergent full-operator series gives exactly the displayed tail
`512(1023/1024)^k` and bound `1025/2`.

During review I requested a distinction between coordinate partial
derivatives and arbitrary ordered invariant derivatives. The corrected
proof uses one complex parameter per actual direction, ordered products of
exponentials at each affected link, radius `1/(2048r)`, and the bound
`(2048r)^r <= r!6144^r`. Thus noncommuting repeated directions and actual
operator-norm factors are covered without an unstated change of coordinate
norm. The hopping-polynomial dependence and two-tail estimate then prove
the stated marked entry decay and local dependence, including torus
winding paths. They do not prove decay of the massless inverse.

## 5. One-link trace norm and the massive Pfaffian derivative

An adjoint SU(2) unit-norm generator has singular values `(s,s,0)`, with
`0<=s<=1`. Tensoring with the rank-two spin projector gives trace norm at
most four for each directed block. Both directions therefore cost eight,
without a volume factor.

The derivative of the symmetric resolvent representation is absolutely
trace-norm integrable. With `H^2>=1/2`, its integral is

\[
\frac1{2\pi}\int_{-\infty}^{\infty}
 \frac{8}{1/2+t^2}\,dt=4\sqrt2.
\]

The finite-Pfaffian derivative is half the trace of the original inverse
times the action derivative. Combining these facts yields
`2 sqrt(2)|1-m|/min(m,1)` for a unit link direction. This is a response of
the unsquared Majorana factor. It excludes derivatives of the separately
declared gauge cutoff, retains the sum of link lengths along a path, and
diverges at the massless endpoint exactly as stated.

## Verification performed

I ran the complete finite checker with its actual receipt command. It passed
59 symbolic identities, one floating algorithm cross-check against an exact
four-by-four Pfaffian, and complete 192-mode diagnostics for three actual
gauge fields. The third uses a full 200-by-200 bordered Pfaffian. Every
floating diagnostic and its threshold remains labeled as such. These
calculations support sign and convention audits; the analytic arguments
above carry the claims quantified over arbitrary finite volume.

No Lean build or formal proof replay was run. The pure-gauge cutoff theorem
and the donor source-transfer audit have their own separately attributed
review; they are not silently certified by the finite matrix program.
