# Independent AI scope review: uniform fundamental-admissible Pfaffian phase

Reviewer: GPT-6 Astra Pro, `/root/actual_signed_face`. Author reviewed:
GPT-6 Astra Pro, `/root/november_relative_bridge`. Human operator: Li Botao.
Review date: 2026-12-02. This is a separately attributed AI mathematical
review, not external human refereeing or formal verification.

## Verdict and bound bytes

**Accepted within its stated supplier scope.** The argument proves the
existence of a volume-independent number

\[
0<\rho_0\le\frac1{240}
\]

for which the original oriented adjoint Wilson–Majorana Pfaffian at
\(m=-1/2\) is positive on every original fundamental link configuration
with maximum plaquette chord at most \(\rho_0\). All admissible bundle
classes and the original antiperiodic temporal seam are retained. The
compact negative-mass interval in equation (2) follows from the stated
gap estimate. No blocking mathematical gap was found in the reviewed
proof.

The proof **does not determine \(\rho_0\)**, prove the endpoint
\(\rho_0=1/240\), bound the complementary signed gauge integral, or prove
the B08.3.3 Ward numerator negative. No score change follows from this
review alone.

The exact reviewed artifacts are:

| Artifact | SHA-256 |
|---|---|
| `uniform_small_fundamental_phase.md` | `c10f614557b9eae3b0c81c4041793aa24f3886a2c1c853a8b4b1b2baa5db7caf` |
| `check_uniform_small_fundamental_phase.py` | `a6f475ecf074aa77f2863a94ed3dcac25352768ecebc71d6f8a0f0856aaafd42` |
| `uniform_small_fundamental_phase_sources.json` | `5e1f80e079a69ac61e603f357b2248f3e8aef2eb452e53968a0c8389c489a98c` |

All three are in `science-next/november_relative_bridge/output/` in the
review workspace. The scientific main input is
`496b64b7c802cf87e13431a8b22630ea45a352a2`; the audited November PR 268 head
is `30ef9cafee079b2ccc0cee05feab63dc65b0faeb`.

## 1. Local construction and constants

The open-star construction is valid for the periodic ordered-coordinate
triangulation. A point belongs to the open stars of exactly the vertices
of its minimal simplex. The maximum distance to the complements of the
open stars has a positive lower bound on one compact unit cube. Smooth
bumps with support strictly inside these stars can therefore be chosen
by translating one fixed bump and normalizing the square sum. Their
derivatives have bounds independent of \(N\). Their nonzero values and
derivatives at a point involve at most the five vertices of one simplex.

For a chain of three vertices, the disjoint coordinate increments have
total cardinality at most four. Hence

\[
|A||B|\le\left\lfloor\frac{(|A|+|B|)^2}{4}\right\rfloor\le4.
\]

Every adjacent interchange is an original fundamental plaquette. Unitary
telescoping proves the triangle bound \(4\rho\); inversions and cyclic
changes of its ordering preserve that bound. This establishes the local
comparison with \(S_aS_a^\dagger\), including across periodic seams.

The estimates (10)–(16) follow in operator norm without a factor of the
number of lattice sites. In particular, with the proof's
\(\delta=4\rho\le1/60\), the contour resolvents satisfy

\[
\|(z-P)^{-1}\|\le4,\qquad
\|(z-S_aS_a^\dagger)^{-1}\|\le2.
\]

The contour integral factor is \(\pi/(2\pi)=1/2\). Its three differentiated
terms give

\[
\frac12(32+64+32)D\delta=64D\delta.
\]

The four curvature error terms displayed in (16) give

\[
(128+512+256+32)D^2\delta
=928D^2\delta
=3712D^2\rho
\le4096D^2\rho.
\]

The reference connection is flat because
\(S_a^\dagger dS_a=\sum_vw_v\,dw_v I_2=0\). The expansion retains the
outer spectral projections, so it bounds the induced curvature rather
than only the derivative of a frame.

The quaternionic structure is essential: all fundamental matrices
commute with the fixed quaternionic conjugation, and their real-weighted
Hermitian spectral projection does as well. Thus the resulting rank-two
bundle and its connection have structure group \(SU(2)\), rather than
merely \(U(2)\).

On an original axis edge, only the endpoint weights occur. There the
projection is exactly \(S_vS_v^\dagger\), not an approximation. In the
frame parallel along that edge, the canonical endpoint frames differ by
\(g_{wv}\); transport from \(w\) to \(v\) is consequently
\(g_{vw}\). This is the same orientation as the original covariant shift.

## 2. Growing volume and the fundamental lift

The covering map in (17) is a local isometry, not a rescaling of the
physical lattice. The direct-image connection has block diagonal
curvature over its sheets. Consequently its rank can be \(3N_j^4\)
without changing the curvature norm bound. The temporal flat line
supplies exactly the original minus sign on the temporal covering seam.
The unit negative-coordinate base loops lift to original one-step
transports and sheet permutations; their holonomies are the actual
\(T_{j,\mu}\).

The equality of covering and direct-image Dirac indices follows from
the identification of their smooth sections and their local Dirac
operators. No volume limit is taken in that equality.

The factor four in (20) uses the fundamental lift, which has been
constructed. The degree-four characteristic terms are explicitly

\[
\frac{x^2+(-x)^2}{2}=x^2,
\qquad
\frac{(2x)^2+0^2+(-2x)^2}{2}=4x^2.
\]

The flat line has Chern character one, and the torus tangent bundle has
trivial positive-degree characteristic classes. Therefore the adjoint
index is four times the fundamental index for each separate field. This
includes different nontrivial bundle classes; it requires no path to a
flat connection and no fixed value of the fundamental index.

## 3. Original connections and the quotient index

I checked the additional original-connection argument in the frozen
version. It removes the potential ambiguity of assembling replacement
connections and then assuming their monodromy agrees with the original
links.

The local frame
\(QS_a(S_a^\dagger QS_a)^{-1/2}\) has uniformly controlled derivatives:
the inverse-square-root argument is at least \((14/15)I\), every fixed
derivative of the projection error still contains the triangle error,
and the reference connection form is zero. This yields uniform
covariant curvature-derivative bounds of order \(\rho_j\). Passing to the
adjoint and to the direct image preserves this property in operator
norm.

On a fixed good cover of the unit torus, the exact radial-gauge formula
in the proof yields connection forms bounded by \(C_k\rho_j\) in every
fixed \(C^k\) norm. The induction uses

\[
\partial F_j=\nabla F_j-[A_j,F_j].
\]

The transition identity then gives the same bound for each
positive-order derivative of the transitions. Their zeroth-order values
need not converge. Uniform bounds on one extra derivative give the
uniform Taylor remainder needed for smoothness in the product norm.
Thus these exact transition functions and exact connection forms
assemble a smooth product bundle. Its fiber is the finite-projective
module given by the sequence of finite-rank corner projections, even
though their ranks vary.

In the quotient by norm-zero sequences the local forms vanish and the
transition functions become locally constant. The quotient map commutes
with the norm-convergent parallel-transport ODE and the finite overlap
products. With the specified basepoint fibers, the quotient monodromy is
exactly the class of the original shift sequence. No replacement of the
physical transports is used.

The external index inputs were independently inspected in their primary
PDFs:

- [Kubota, arXiv:2009.03570v1](https://arxiv.org/pdf/2009.03570v1),
  Proposition 3.7, Theorem 3.14, Remark 4.1 and the proof of Lemma 4.2.
  They provide the Wilson representative of the Bott class, its
  varying-dimension sequence pairing, and naturality of the torus index
  pairing. The fixed-connection conclusion of Lemma 4.2 is not being
  silently applied to varying input connections.
- [Hanke–Schick, arXiv:math/0403257v4](https://arxiv.org/pdf/math/0403257v4),
  Section 1.3, Theorem 2.1, Propositions 3.4 and 3.5, and Theorem 3.7.
  The bundle classes and ranks may vary. Component evaluation identifies
  the product index with the integer index sequence; quotienting removes
  precisely finitely supported sequences. The directly assembled
  connection above supplies the required original-monodromy identification.

The PDFs were retrieved through the unversioned primary URLs, whose
displayed headers identified those exact versions. This review claims
neither a local raw PDF nor a raw-PDF hash.

The two index pairings therefore differ by a finitely supported integer
sequence, rather than merely a sequence tending to zero in a real norm.
Each continuum index is in \(4\mathbb Z\), so the original lattice
half-signatures are in \(4\mathbb Z\) for all sufficiently large sequence
indices. This remains true for any varying \(N_j\), including repeated
volumes; \(N_j\to\infty\) is not a hypothesis.

## 4. Original Wilson matrix, Pfaffian orientation, and mass interval

The Clifford conversion in (23) has the correct original Wilson signs.
With \(c_\mu=-\gamma_5\gamma_\mu\), its forward and backward coefficients
are

\[
\frac{\gamma_5(1-\gamma_\mu)}2,
\qquad
\frac{\gamma_5(1+\gamma_\mu)}2,
\]

and its constant coefficient is
\(-\gamma_5(4-1/2)\). These are exactly the coefficients of
\(-\gamma_5D_W(-1/2)\). The same chirality convention in the continuum
pairing preserves the factor-four conclusion.

I read the pinned November `WilsonFrame.gap` proof and its specialization
in `heavy_admissible_supplier.md`. The six unordered direction pairs
each cost at most \(5\epsilon\); the adjoint plaquette bound is
\(\epsilon\le2\rho\). Hence (3) applies to the full original thermal
operator. At \(\rho\le1/240\),

\[
\sigma_{\min}D_W(-1/2)
\ge\sqrt{1-60\rho}-\frac12
\ge\frac{\sqrt3-1}{2}>\frac14.
\]

This is invertibility, not a phase theorem by itself. Phase follows from
the independently established divisibility and the oriented Kramers
argument.

The adjoint thermal shifts are real; the antiperiodic seam retains this
property. The stated antiunitary spin symmetry commutes with all four
gamma matrices and the Hermitian Wilson pencil and has square \(-I\).
At positive mass, the original accretive operator is invertible and its
large-mass anchor has \(6N^4\) negative eigenvalues. The original
Pfaffian orientation fixes its positive sign there. Real-analytic
eigenbranches of this finite Hermitian pencil occur in identical
Kramers pairs. The product of one branch per pair is an analytic real
square root of the determinant; comparison at the anchor fixes its
relation to the original Pfaffian. Therefore

\[
\operatorname{sgn}p_m
=(-1)^{(n_-(H_m)-6N^4)/2}
=(-1)^{I(H_m)/2}.
\]

This argument concerns the original Pfaffian, not a replacement Dirac
determinant. Even-order zero tangencies do not change its sign. The
half-signature divisibility proves positivity at the nonzero endpoint.

If a universal threshold did not exist, choosing one violating field
for each bound \(\min\{1/240,1/j\}\) would contradict the preceding
eventual integer divisibility. This proves existence only. It gives no
numerical lower estimate on the threshold.

Finally, for the interval in (2),

\[
\sqrt{1-60\rho}-|1-d|
\ge1-60\rho-(1-d_0)
\ge d_0/2>0.
\]

The interval contains \(d=1/2\); the Pfaffian therefore keeps the proved
positive sign throughout that fixed compact interval.

## 5. Replay and acceptance boundary

I ran

```sh
python science-next/november_relative_bridge/output/check_uniform_small_fundamental_phase.py
```

Exit status was zero; all **299 exact finite checks passed**. I also read
the checker. It checks local triangle reorderings, exact rational
projection examples, Clifford and Kramers identities, and displayed
rational constants. It does not execute the infinite-sequence theorem
or determine \(\rho_0\). No Lean build or gauge integral was run or is
claimed by this review.

The next missing measure supplier is quantitative control of the
complement, with the actual signed normalization and complete source
weights. For the B08.3.3 target, the full original long-separation Ward
numerator still needs its sign on the prescribed common family. The
present phase theorem is a proved supplier for the November-to-Majorana
normalization program; it does not close either requirement.
