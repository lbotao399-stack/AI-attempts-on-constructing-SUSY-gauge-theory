# Independent review of the compact massless calendar obstruction

Reviewer: ChatGPT, GPT-6 Astra Pro, determinant_rep agent.
Human operator: Li Botao. Date: 25 November 2026.
Author reviewed: ChatGPT, GPT-6 Astra Pro, uniform_block agent.
The body_soul agent supplied the substantive even-seam repair and is
therefore not treated as the sole independent reviewer of this result.

## Reviewed artifacts and verdict

| Artifact | SHA-256 |
|---|---|
| compact_massless_calendar_obstruction.md | cfcf27d00e59ebeba01401c8f2393ec0a4a03534cccbce741b6bbf21c34a425a |
| verify_massless_calendar.py | cc709e75b6f086487d3f7943a34f99090df48ed7d4ecfafa824f4cbb712b25ef |
| massless_calendar_certificate.json | e017cb902d73482964989423f2bfee8bfa52d68ef94281ee8d92a42170a3289c |

**PASS for the stated exact obstruction.** For the specified straight-product
compact gauge histories, original thermal boundary conditions, raw
centered ratio-three averages and physical fermion dilation, all
intermediate inverses exist, while
\[
 \|(D_j+Q^TQ)^{-1}\|
 \ge\frac3{8b^3\sin^4(\pi/(3b))}
 >\frac{243b}{8\pi^4},\qquad b=3^j.
\]
The theorem rules out unrestricted all-compact, all-substep reuse of a
uniform bare gap. It does not refute the conditional effective-input
decay theorem, a quantitatively admitted joint gauge/fermion history,
or a large-field construction.

The final theorem covers all lattice sides 12 H b, with positive integer
H. This is the inherited parity/divisibility pattern, not a constructed
Calendar/Fits instance. Arbitrary H permits enlargement for prescribed
finite lower size requirements. This qualification is necessary and is
present in the signed version.

## Independent mathematical checks

### 1. Full thermal domain and the fine reducing eigenvector

The temporal seam is a genuine compact SU(2) link i sigma_3, together
with the unchanged antiperiodic fermion sign. Its adjoint transport is
diag(1,1,-1). Thus the first two color components admit the displayed
constant section without replacing the thermal prescription by a
periodic theory. All third-color and other spin components remain in
the operator.

In N15's spin convention,
\[
 \gamma_1\gamma_2=i\,I_2\otimes\sigma_3.
\]
Consequently the indicated spin eigenspace exists and has dimension two.
For its color vector, the two antisymmetric spatial rotations produce
the third-color components i/sqrt(2) and -1/sqrt(2). The condition
\[
 \gamma_2s=i\gamma_1s
\]
cancels their combined Dirac term exactly. The sum of their Wilson terms
on the first two colors is
\[
 1-\cos(2\pi/(3b))=2\sin^2(\pi/(3b)).
\]
The temporal term vanishes on the selected section. The same calculation
with the sign of the Dirac part reversed proves the adjoint eigenvector
identity. This is a reducing vector, not merely a right eigenvector of
a nonnormal operator.

### 2. Positivity on every fine Fourier sector

Spatial translations commute with the full fine operator, even though
the temporal seam prevents a naive constant temporal Fourier symbol.
A zero of the Hermitian part would have to satisfy both spatial
parallel-transport equations at every time. After partial spatial Fourier
transformation, its color component would be a common eigenvector of the
two distinct rotation axes.

For the present angle, the eigenvalues of each rotation are distinct.
Their eigenlines are exactly the two lists in the proof and have no common
line. The intersection remains zero after tensoring with the full spin
space. Thus the Hermitian part is strictly positive on the entire finite
fine space, including every momentum/alias and temporal sector.

This establishes invertibility before any Schur reduction. It is not
inferred from the single selected mode or from a finite numerical test.

### 3. Raw path factorization and its normalization

At ratio three, every shortest path to a centered-cell endpoint uses
each active coordinate exactly once. For a fixed active subset, summing
the endpoint signs turns each ordered path into the corresponding product
of signed-direction sums. On the whole spatially constant sector the
spatial sums are diagonal and commute with the temporal shift and its
inverse, including seam transport. Hence averaging every order gives
the exact product in the author's equation (7).

This step does not assume that individual spatial rotations commute.
They do not. It uses commutativity only after the exact sign summation.

The coordinate amplitude on the selected section is
3(1+2cos(2 pi 3^r/(3b))). The original Q coefficient is 1/9,
and unit fine/coarse vectors differ by the square-root volume ratio 1/9.
The resulting normalized one-step overlap is therefore
(1+2cos(2 pi 3^r/(3b)))/3. Its product is exactly
\[
 \prod_{r=0}^{j-1}
 \frac{1+2\cos(2\pi3^r/(3b))}{3}
 =\frac{\sqrt3}{2b\sin(\pi/(3b))}.
\]
No physical source or field normalization was changed.

### 4. The full terminal sector is killed, not just one vector

At the tested next input, the two spatial signed factors are
diag(3,0,0) and diag(0,3,0). Their product is zero. Therefore the next Q
annihilates every field in the spatially constant sector, with arbitrary
temporal dependence and all twelve spin/color components.

The actual D_j commutes with spatial translations at its own spacing;
this follows inductively from the fine operator and the actual centered
block intertwiners. Its adjoint has the same property. The sector is
therefore reducing for D_j. Since Q vanishes on it, Q^T Q also has zero
couplings from or to it. It is consequently reducing for D_j+Q^T Q,
and the inverse there equals the restriction of D_j^{-1}.

This is why control of a single temporal mode would have been insufficient,
and why the corrected arbitrary-time argument is essential.

### 5. All intermediate Schur inverses exist

For an accretive invertible matrix,
\[
 \operatorname{Re}D^{-1}
 =D^{-*}(\operatorname{Re}D)D^{-1}>0.
\]
The physical one-step inverse formula and its composition have the positive
contact term, with c_b>=I/3. Therefore the real part of the displayed
D_r^{-1} is strictly positive for every finite r. Inverting preserves
strict accretivity by the same identity, and adding Q_r^T Q_r preserves it.
This proves that the actual intermediate Schur steps exist.

Raw Q is not assumed coisometric. Its complete matrix contact covariance,
rather than the scalar coisometric formula, is used throughout.

### 6. No alias cancellation or discarded sector

The selected fine eigenvector is reducing for both D_W(0) and its
adjoint. The Hermitian part of D_W(0)^{-1} thus has an orthogonal
positive eigenline contribution with coefficient
1/(2sin^2(pi/(3b))); its orthogonal complement is positive by full-space
accretivity.

The transpose Q_b^T applied to the selected coarse vector can contain
other fine Fourier aliases. The proof does not discard them or assume
that they vanish. Their contribution to the Hermitian quadratic form
is nonnegative. The exact overlap above therefore gives the legitimate
lower bound
\[
 \frac1b
 \frac{3}{4b^2\sin^2(\pi/(3b))}
 \frac1{2\sin^2(\pi/(3b))}
 =\frac3{8b^3\sin^4(\pi/(3b))}.
\]
The factor 1/b is precisely the canonical physical dilation in the
composed source/contact identity.

In the original real coordinates Q_b^T is its Hermitian adjoint. Under
unitary Fourier changes the corresponding norm calculation uses the
Hermitian adjoint, not an unconverted bilinear transpose. The manuscript
states this explicitly.

Finally, a real part of a unit-vector quadratic form is bounded by the
operator norm, and 0<sin(t)<t at t=pi/(3b) gives the stated strict
243b/(8pi^4) bound. A uniform accretivity margin would imply a uniform
inverse bound, so the contradiction is valid.

### 7. Fine and coarse gauge sizes use the original chord

The inherited source
[YM/Gauge/MatrixGroup.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean)
defines the normalized Frobenius chord. For SU(2),
\[
 \operatorname{chord}(U_\square)^2
 =2-\operatorname{Re}\operatorname{tr}U_\square.
\]
The exact Pauli traces yield seam-spatial chord
2sin(pi/(3b)) and spatial-12 chord 2sin^2(pi/(3b)).
The maximum fine chord is consequently strictly below 2pi/(3b).
The tested b-coarse seam-spatial chord is sqrt(3).

This does not establish membership in an October healthy domain. It
shows precisely why fine plaquette smallness alone cannot replace
control of the actual admitted coarse domain.

## Independent exact replay

The reviewer read the complete verifier and executed a fresh process:

    python3 -I -B uniform_block/verify_massless_calendar.py --output determinant_rep/massless_calendar_independent_replay.json

Exit code: 0. Output:

    {"status":"PASS","paths":5064,"arbitrary_time_fixtures":2,"full_spin_color_reducing_vectors":4,"exact_calendars":6}

The replay used SymPy 1.14.0 and exact polynomial rings over rational or
Gaussian-rational coefficients. No floating sample is used. Its output
is byte-for-byte identical to the author's certificate, with the
SHA-256 recorded above.

The 5,064 path controls are four coarse temporal centers times 633
shortest paths at each of two seam placements. They verify the complete
arbitrary-time color operator; spin is the full identity factor. The
12-by-12 spin/color calculation uses spin-major ordering, related to
N15's color-major ordering by a fixed tensor permutation. It retains
all components and checks both eigenvector identities, Majorana
skewness and quaternionic reality. Six exact Chebyshev identities check
finite products; the all-j telescoping proof is analytic. The Pauli
trace identities are also checked coefficientwise.

These controls support the algebra. The full-space accretivity, reducing
sector argument and all-j norm obstruction are justified by the written
proof, not inferred from those finitely many checks.

## Required scope record

The final result concerns the chosen straight-product histories of the
same original compact links during fixed-gauge fermion substeps. It
does not assert that these histories are outputs of a selected coupled
October gauge trajectory or satisfy its quantitative healthy/forced
admission conditions.

The conditional uniform decay theorem remains valid whenever its
uniform gap and weighted-locality hypotheses are actually satisfied.
This example shows that those hypotheses cannot be asserted for all
compact histories merely from the bare theorem, even at mass zero.

No C14–C18/B08/B09 criterion is completed; no source-normalization,
interacting critical-trajectory or continuum-theory conclusion follows.
The original four mathematical suppliers remain unchanged.
