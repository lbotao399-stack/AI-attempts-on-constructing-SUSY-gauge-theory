# Weighted-current continuation: exact score, Haar and transport bounds

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Authors and distinct AI reviewers: ChatGPT, GPT-6 Astra Pro,
`/root`, `/root/weighted_source`,
`/root/ward_cancellation`, and `/root/moment_control`.
Task `cliff40-15`, Issue 149, PR 166.
Input commit: `b9166c73bd3c4f1504f9ae9967b56086e67c199f`;
complete input tree: `ba04ef079e4ca077620022e5cdaf6203f159560b`.

**New mathematical estimates are proved and separately reviewed.
The actual physical numerator signs and admissible mass construction
remain unproved. The supported Wilson score is 40.44.**

## Complete new estimates

All statements use the original Wilson–Majorana law, full canonical
Fock density, every link representation, every source/spinor output,
the original physical trace and both thermal arcs. The mass cap is
\(|m|\le1/2592\). Actual-current applications use beta>=4,
\(t=N/3\), \(3\mid N\), \(N\ge36\); the prescribed running family is
\(\beta_N=4\log N\), \(g_N^2=1/\log N\).

### 1. Sharper centered kinetic score

The full Bessel integral gives

\[
0\le
\partial_\beta^{(e)}\log K-(\partial_\beta\log\lambda_0)I
\le
\frac{-\log(K_e/\lambda_0)}{\beta\log2},
\qquad \beta>0.
\]

Its application to the entire original current proves a first-score
form bound with right side
\(2^{45}[1+\log(1+\beta)]/(3\beta\log2)\), using exactly the
original denominator \(N^3Z_Nc_2(t)\).
See [complete proof](source/sharper_centered_score_form.md) and
[distinct review](moments/review_centered_score.md).

### 2. Local density envelope independent of beta

The complete positive density and an exact Wilson-mixture maximum
argument give

\[
\boxed{
\frac{T}{\|T\|_{\rm kin}}
\le
6^{3/2}e^{6\pi/(1+m)}
\frac{K_e}{\lambda_0(\beta)}.
}
\]

The identity on all other original variables is understood.
The exact full Haar integral proves
\(\lambda_0(6\beta)\ge6^{-3/2}\lambda_0(\beta)\).
The constant no longer contains the previous power of beta.
See [complete proof](moments/weighted_local_transport.md) and
[distinct review](source/review_weighted_local_transport.md).

### 3. Improved square-root Wilson transport

The complete spin coupling gives

\[
\boxed{
\|[K_e^{1/2},U_e^{\pm1}]\|^2
=\sup_{n\ge0}
(\sqrt{\lambda_n}-\sqrt{\lambda_{n+1}})^2
\le
\lambda_0(\beta)\min\{1,2/\beta\}.
}
\]

Density weighting and the exact full clover expansion give

\[
\|(vF_m^{\rm can})^{1/2}[K^{1/2},U_e]\|^2
\le
\frac{2\,6^{3/2}e^{6\pi/(1+m)}}{\beta}\|T\|_{\rm kin},
\]

\[
\left\|(vF_m^{\rm can})^{1/2}
\left[K^{1/2},\frac4{N^3}\sum_x\sum_{i<j}
\operatorname{tr}_2F_{ij}(x)^2\right]\right\|^2
\le
\frac{73728\,6^{12}e^{48\pi/(1+m)}}{\beta}\|T\|_{\rm kin}.
\]

The unchanged full-current applications, with the retained transfer
half-power, are written in full in equations (19)--(20) of the
[proof](kinetic_square_root_rate.md).
See its [distinct review](moments/review_kinetic_square_root.md).
The earlier independently proved square-root-holder bound remains
valid; the smaller of the two constants may be used.

### 4. Squared score and full mixed score–Haar control

The new positive envelope yields

\[
\left\|
T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]
\right\|^2
\le
\frac{4\,6^{3/2}e^{6\pi/(1+m)}}
{e^2\beta^2(\log2)^2}\|T\|_{\rm kin}.
\]

For every complete smooth input, the full three-color mixed row obeys

\[
\sum_{j=1}^3
\left\|
T^{1/2}
\left[\partial_\beta^{(e)}\log K
-(\partial_\beta\log\lambda_0)I\right]L_e^j f
\right\|^2
\le
\frac{256\,6^{3/2}e^{6\pi/(1+m)}}
{e^4\beta(\log2)^2}
\|T\|_{\rm kin}\|f\|^2.
\]

The corresponding right-generator bound is included. Here e in
exponential constants is the base of the natural logarithm; a
subscript e labels the original link. Complete proofs of bounded
closure, second/fourth angular estimates and the unchanged physical
current substitution are in
[score and Haar forms](moments/weighted_score_and_haar_forms.md) and
[mixed score–Haar control](ward/mixed_score_haar_control.md).
The latter also supplies independent full-kernel angular estimates,
including \((60\beta^2+9\beta)/16\) for the squared Casimir.
See the [distinct review](source/review_square_root_and_moments.md).

### 5. Combined Ward cancellation, with every contact

Full Haar integration cancels the complete point-split cubic
against the gauge-force contribution. Both gauge and fermion
source contacts are displayed; they vanish at the prescribed
separation by the original supports. The surviving transverse
identity is

\[
b_1\tau_2-b_2\tau_1
=-m(c_1\tau_2-c_2\tau_1)
+\tau_1\partial_0^cc_1-\tau_2\partial_0^cc_2.
\]

This is a useful complete-defect organization and a consequence
of the original Ward equation, not a new sign theorem.
See [complete calculation](ward/complete_defect_cancellation.md) and
[distinct review](source/review_complete_defect_cancellation.md).

## Exact physical boundary and score

The weighted applications above retain both \(T^{1/2}\) and the
normalization \(\|T\|_{\rm kin}N^3Z_Nc_2(t)\). They do not identify
it with a current norm after a thermal half-step is removed.
The actual electric remainder also contains the complete source
\(K^{1/2}vF_m^{\rm can}[\lambda_b^j(x)]K^{1/2}\) between the
centered score and Haar derivative in some of its original orders.
That source cannot be commuted away. Its entire ordered comparison
with the actual integrated current remains missing.

The [distinct acceptance review](source/whole_packet_acceptance_review.md)
checks the exact immutable map and ledger, the complete alternative
controlled-residual construction, and the user's standing refinement
authorization. It finds no new completed nonduplicate leaf:

\[
\text{new credit}=0,\qquad
\frac{1011}{25}+0=40.44,\qquad
\frac{81}{2}-\frac{1011}{25}=\frac3{50}.
\]

The ledger, criteria, weights and both assessments are unchanged.
General theta remains unassessed. The requested physical conclusion

\[
g_N^2=\frac1{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0
\]

has not been proved.

## Verification and provenance

The complete commands and frozen hashes are recorded in
[verification_manifest.json](verification_manifest.json).
The new exact checks are:

- One centered-score group with six certified complete-tail Bessel
  interval cases.
- Three square-root groups, including eight certified complete-tail
  Bessel difference cases and exact coupled-spin/constants algebra.
- Three mixed score–Haar groups with 43 exact assertions, including
  full quaternion Haar derivatives, the squared radial Casimir and
  the actual thermal exponent identities.

Thus this continuation has \(1+3+3=7\) primary mathematical check
groups. They supplement the written all-representation proofs;
they do not execute the interacting N=36 integral or establish the
missing physical sign. No new bookkeeping logic is introduced.

Each lane's source registry records original commit, repository path,
Git blob and content hash. Downloaded input copies are local working
caches and are omitted from this publication; the cited input files
remain unchanged in the repository or at the stated historical commit.
No scientific result or verification receipt is a claim of external
human refereeing or formal proof-assistant verification.
