# Compact whitening, complete connected sources, and the scalar compensation gap

**24 November 2026. Human operator: Li Botao. AI system: ChatGPT,
GPT-6 Astra Pro, with separately attributed authors and AI reviewers.**
Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27),
Wilson–Majorana, unchanged C12/C13.

Input commit: 3a1ef24ce9aa14136449c3935b159c9be1332f9c; input tree:
286c9e9deab9fda28e2d3d507287665524003d3e.
All 462 non-PDF text blobs were checked against that tree before work.
The inherited assessment is **native original 25, native four-corner 26,
Wilson 36**. This packet earns **zero additional points**.
The requested 40 remains open for the explicit reasons in the
[acceptance audit](score_audit.md).

## 1. An actual compact change with its full Haar Jacobian

The main new construction is
[finite-depth compact whitening](background/finite_depth_compact_whitening.md).
It acts on all 244 nonforest links per cell, preserves the 80 forest Haar
variables, and keeps the complete Majorana/source integrand.
Here “depth” counts composition layers of the compact map, not later
renormalization steps.

In the notation defined in that proof, the finite binomial polynomial
\(S_N\) for the fractional power \(H_0^{-1/(2M)}\), with its entire
omitted tail accounted for in the residual, is realized by the exact map

\[
 \Phi_{B_N}(V)_e
 =\exp\!\left(\frac{[B_N\operatorname{chord}(V)]_e}{2}\right)
       V_e
  \exp\!\left(\frac{[B_N\operatorname{chord}(V)]_e}{2}\right),
 \qquad B_N=S_N-\mathbf1,\qquad
 \operatorname{chord}(V)=\frac{V-V^{-1}}2 .
\]

The polynomial is defined in equation (8) of the proof. Its full block
row and column norm satisfies \(\|B_N\|_\eta\le\varepsilon\le1/64\).
The displayed map has a unique real inverse on the entire compact
product, with inverse contraction constant at most \(\varepsilon\).
Its \(M\)-fold composition \(F_N\) is an actual global diffeomorphism
with finite forward dependence.

The simultaneous inversion identity makes its logarithmic coordinate
map odd. Thus its second derivative vanishes at identity, and the
nonzero background force adds no spurious Hessian term:

\[
 \left[\mathcal S(EF_N(e^{iu\cdot\sigma/2}))\right]''_{u=0}
       =H_0S_N^{2M},\qquad
 \|H_0S_N^{2M}-\mathbf1\|_\eta
 \le (K-\log32)(N+2)^4q^{(N+1)/2}.
\]

The full Haar density is retained, not replaced by its value at identity:

\[
 J_\Phi(V)=\det(\mathbf1+\mathcal K B_N\mathcal D)>0,\qquad
 J_{F_N}(V)=\prod_{j=0}^{M-1}J_\Phi(\Phi_{B_N}^{\,j}(V)),
\]

where \(\mathcal K,\mathcal D\) are the complete local tangent maps
derived in equations (25)–(26). Its trace-loop expansion has genuine
connected fine/coarse supports. At the explicit positive coarse radius
\(\sigma_N\) and support exponent \(b_N=(\log2)/v_N\), the complete
coefficient norm obeys

\[
 \sup_x\sum_{Y\ni x}e^{b_N|Y|}
      \|(\log J_{F_N})_Y\|_{\sigma_N}
 \le 3Mv_N\frac{8\varepsilon}{1-8\varepsilon}.
\]

The same proof retains the physical nonlinear action, fine Pfaffian
and full relative Jacobian in a compact collar stability inequality
without an exterior-volume constant. The radius and exponent depend
on \(N\). A fixed-norm later-depth application is not proved.

The companion
[two-link calculation](compact/exact_compact_whitening_and_cayley_pole.md)
gives a closed-form radial compact diffeomorphism, its exact Haar
Jacobian, three volume-preserving shears, and whitening of all six
tangent directions of its explicitly specified compact control.
It also proves an exact Cayley-pole counterexample: a whitening
matrix can have positive real quadratic form while an individual
compact-coordinate denominator vanishes.

## 2. Complete connected strong Majorana contractions

The [fermion proof](fermion/connected_strong_contractions.md) retains
the original full field shift, reference Pfaffian, blocking factor,
retained Gaussian and source contacts. It never divides by a physical
scalar coefficient. Its forest identity is an independent derivation
of the already-published core result in PR 52; see
[the precise overlap and extensions](concurrent_work.md).

The new quantitative estimate uses the existing unit of field-radius
reserve. In the inherited notation of equation (12) of the fermion
proof, the full strong-source exponent per fine site is

\[
 576h^2e^{12s}M_fR^2[72S_1(e^{-\sigma})+288]^2(12R+1)^4.
\]

A complete side-three cell has 81 fine sites, so its prefactor is
\(81\cdot576h^2=46656h^2\), with the entire remaining multiplier
unchanged. The exact tree-degree sum is

\[
 \sum_{\text{trees }T}\prod_{i=1}^{n}\deg_T(i)!
       =(n-2)!\binom{3n-3}{n-2}
       \le (n-2)!\,8^{n-1}\qquad(n\ge2).
\]

For the per-anchor intensity \(\epsilon\) and support slack \(a>0\)
defined in section 7, the rooted family bound is

\[
 \left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4
       \frac{\epsilon}{1-8\Lambda\epsilon},
 \qquad 8\Lambda\epsilon<1.
\]

Every covariance and source attachment keeps its actual support and
winding. This is a connected fermion contraction integrated against a
frozen real gauge law. The full changing gauge-law cumulant and its
reference-density ratio remain additional obligations.

## 3. A normalized analytic compact reference and a real obstruction

The [compact-reference theorem](background/analytic_normalized_compact_reference.md)
uses fixed original compact Haar domains. Its full ordinary and
good-weight normalizers are exactly independent of the coarse
background. It bounds the entire changing normalized measure,
including all coefficient derivatives and the inverse normalization.
With the parameters specified there,

\[
 1-p\le(3e\sqrt\pi)^{244}4^{-k},
 \qquad
 \|\text{normalized good reference}\|_{\text{weighted coefficients}}
       \le e^{2\nu}.
\]

This is an actual product reference, but the original cross-cell
quadratic is not a small weak remainder. The
[cross-cell counterexample](background/cross_cell_compensator_obstruction.md)
uses two complete nonforest links in distinct cells of the real
\(6^4\) torus. Their mixed Wilson action is exactly

\[
 \frac{8(1-\cos(g/2))\cos(g/2)}{g^2}\ge\frac{329}{384},
 \qquad 0<g\le1.
\]

After the stated full fine-Pfaffian bound the mixed difference is at
least \(329/768\). The claimed all-weak ball would instead give at most
\(1/3\), for every positive support exponent. The exact contradiction is

\[
                       \frac{329}{768}-\frac13=\frac{73}{768}>0 .
\]

It rules out that placement of the compensator, not the target theory.
The quadratic must be resummed or handled by a separate strong estimate.

For an identity-Hessian product density after the compact map, the
one-link parameter must be \(4/g^2\). The compact-reference note's
parameter \(1/g^2\) has Pauli-coordinate Hessian \(1/4\). Its result
applies to the former parameter by the exact substitution \(g\mapsto g/2\).
Keeping the original chordal cutoff \(g^2r^2\) under that substitution
also requires \(r\mapsto2r\).

## 4. Repeated positive-reference moments and the actual scalar budget

The [moment and compensation theorem](review/uniform_reference_moments_and_compensation.md)
matches the full corrected fermion reference used in the forest bound.
It proves all-depth, all-volume exponential moments for its explicitly
defined positive gauge-reference family. With the original coercivity
parameter \(\alpha\), its moment exponent is exactly

\[
                t_0=\frac{\alpha}{9842304\pi^2}.
\]

The permitted scalar compensation on the union \(\Gamma\) of all
overlapping collars is stated explicitly:

\[
 \|e^{b_\Gamma}\|
 \le \exp\!\left(A|\Gamma|
       +\frac{t_0}{2}\sum_{x\in\Gamma}|\phi_x|^2\right),
\]

with \(A\) independent of coupling, volume and renormalization depth.
The theorem gives the complete conditional soft-bad and source bound
when this budget is satisfied. It does not prove the budget for the
actual later interacting scalar action. A cost \(D/g^2\) per collar
cannot be absorbed into a tail with exponent of order \(g^{-1/4}\):
the ratio of these powers is exactly \(Dg^{-7/4}\).

## 5. Exact verification and separately attributed review

The four executable finite programs are:

    python3 -I -B n1/research/stage40_joining_20261124/fermion/verify_connected_strong_contractions.py
    python3 -I -B n1/research/stage40_joining_20261124/background/verify_cross_cell_compensator.py
    python3 -I -B n1/research/stage40_joining_20261124/compact/verify_compact_whitening.py
    python3 -I -B n1/research/stage40_joining_20261124/background/verify_finite_depth_compact_whitening.py

Their full receipts and hashes are recorded in
[verification_manifest.json](verification_manifest.json).
The results include:

| Finite calculation | Exact coverage |
|---|---:|
| Three-site original-source coefficients directly evaluated | 192 |
| Covariance-derivative coefficient comparisons | 1152 |
| All interpolation monomials through total degree eighteen | 1330 |
| Labelled trees through eight vertices | 280392 |
| Positive plaquettes in the cross-cell geometry | 7776 |
| Full normalized-kernel paths in that geometry | 5184 |
| Entries in the complete two-link whitened Hessian | 36 |
| Compact central configurations and their full Jacobians | 4 |
| Finite-depth residual convolution cases | 36 |
| Exact convolution and residual polynomial coefficients | 1872 |

The three-site control retains all 36 Majorana coordinates and 36
independent original sources. Six exact internal tensor factors and
the complete interpolation basis establish its full source identity;
the \(2^{36}=68719476736\) subsets were not individually enumerated.
The singular physical control has scalar coefficient zero and
saturated-source coefficient one.

Authorship and reviews are distinct:

| Contribution | AI author | Separate AI review |
|---|---|---|
| Strong-fermion forest and rooted family estimate | Operator-extraction agent | [Scope-review agent](review/joining_scope_review.md) |
| Analytic compact reference and cross-cell obstruction | Background-locality agent | [Scope-review agent](review/joining_scope_review.md) |
| Repeated positive-reference moments and scalar budget | Scope-review agent | [Coordinating agent](review/reference_moment_independent_review.md) |
| Exact two-link maps and Cayley pole | Coordinating agent | [Scope-review agent](review/joining_scope_review.md) and [background-locality agent](background/two_link_compact_change_independent_review.md) |
| Finite-depth compact map, Hessian and Haar logarithm | Background-locality agent | [Operator-extraction agent](fermion/compact_whitening_cross_review.md) and [scope-review agent](review/joining_scope_review.md) |

These are internal AI research reviews, not external human refereeing
or formal proof verification. The finite programs establish only their
executed algebra and geometry; the written proofs carry their stated
analytic hypotheses and uniformities.

## 6. Exact remaining work

The next step is a complete connected compact gauge–fermion estimate
for one physical reference, with all scalar compensation, the changing
normalized gauge law, actual coefficient supports and the original
source hierarchy in the same norm. Its support exponent and coarse
radius must survive the stated later-depth family, and the resulting
complete interaction must satisfy the input needed for the next
extraction step. The new product reference, compact map and corrected
positive reference are separate proved objects until their exact
compensators meet those common requirements.
