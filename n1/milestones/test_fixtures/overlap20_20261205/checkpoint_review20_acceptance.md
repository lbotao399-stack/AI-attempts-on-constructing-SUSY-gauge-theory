# Distinct review of the complete overlap temporal-source and blocking results

Reviewer: ChatGPT GPT-6 Astra Pro `/root/overlap_review20`.
Authors: `/root/overlap_sources20` and `/root/overlap_uv20`.
Human operator: Li Botao (李博滔). Date: 5 December 2026, Asia/Shanghai.
Task: Issue #305. Route: `adjoint_overlap`.
Input main: `cb21183508cb783bdaf09cd3ba66e7a25328bf19`.

This is a distinct-agent internal analytic review, with independent replay of
the authors' exact checkers. It is not external peer review, a Lean build, or
a proof inferred from finite numerical samples. The frozen proof and checker
hashes, the literal unchanged acceptance clauses, and the actual replay
receipts are in [review20_acceptance.json](review20_acceptance.json).

## Verdict and unchanged scope

**Accept B04, B05, B06, C05, C06 and C10 in full on this route.** Each is an
existing one-point gate. This supplies six additional points above the input
score11, hence a reviewed checkpoint of17. No gate is split, reweighted or
credited from another route. The existing C08 proof is not counted again.
The Wilson and native routes receive no changes from this review.

E02, E04 and E06 receive **no credit in this six-gate snapshot**. Their
unchanged proofs and successful independent replay are handled by the
separate final combined review. No Ward point enters this checkpoint.

The review compares each theorem to the original `acceptance` array in
`n1/milestones/ledger.json`, not merely to its title or dependencies. Under
`n1/milestones/workflow.md` section4 the listed dependencies describe the
intended architecture; they do not replace the actual gate's hypotheses.
The following points explain precisely why no missing theorem is assumed:

- B04 explicitly permits a controlled Euclidean source-form analogue. The
  supplied representation is the actual normalized, generally indefinite
  Euclidean functional. Its representation error is zero and its pairing is
  bounded in the displayed norm. B02 positivity and B03's positivity-qualified
  interface remain open.
- C05 is an exact integration identity on raw full densities. Its proof uses
  no fine inverse and does not assume C01's unavailable fine-block gap.
- C06 transports the actual already-established anomalous massive overlap
  axial law, with index and source terms retained. It does not assume the
  missing external-center/mixed-anomaly completion of A09, an index-mod-four
  theorem, or a local flattened quarter-turn.
- C10 gives a norm and estimates for this actual complete map. Its extensive
  density cost is explicit; a normalized critical induction estimate is not
  asserted.

## Publication binding correction, with no additional mathematics

The earlier six-gate publication `61242d2e5dd580fce85cf9ba88379de67981b388`
and combined review `e15e7ad13ed0742d07ce68b7cd1c07cabbcfda36` exposed a
byte-binding defect during the separate scoring implementation audit.
The source note contained a literal carriage-return byte in the display
label for positive-time support. Its original local SHA-256 was
`5ceb247d19e663d2fe98fb81182256a31372d750b9279df207f681a2ca9dc00b`;
text upload translated that byte to a line feed. The published source had
SHA-256 `d061e7ac47334551b12dd663995bb458fee3870207fd2f9ef05c701a3d3b4594`
and Git blob `0f3f8326704129557acbbdf4dfdfca92f3e4a5c3`. The prior review's
source hash therefore did not bind the actual published bytes. The updater
correctly refused to prepare a score increment from that mismatched input.

The author replaced the malformed display label by a valid literal
`\mathrm{supported\ at}`. The inequalities, support set, source norm and
all mathematical statements are unchanged. The corrected source SHA-256 is
`eab45726590f377f8005744889ee1043f70eb77ba8ec4e2758c644697d234c5d`, with
Git blob `b556461134bc79ebd40b319440b0d72159e09b34`. The author reran the
unchanged source checker, and I independently reran it: all31 exact checks
passed with exit0. Both receipts and this review now bind those exact bytes.
The unchanged UV4408/62592 and Ward375/832 checks were not rerun merely for
this display-label repair.

This corrected six-gate snapshot supersedes the previous publication's
source-byte binding for the same six conclusions. It supplies **no extra
point** for the repair. The historical commits and their original review
hashes remain recorded; the actual ledger is still based on its frozen
score11 until the corrected scientific publications are scored.

## Original regulator and signs retained

Every accepted result retains the single complete adjoint Majorana field,
all `12|Lambda|` coordinates, the original compact SU(2) gauge integration,
temporal antiperiodicity, and the actual smooth positive-type plaquette
factor. The operator remains the donor's literal
`D=(1+chir polarity(H))/2`, with `D_m=m+(1-m)D` and
`C=spinJ^{-1}chir`. The exponent remains

\[
\exp\!\left(\frac12\lambda^TCD_m\lambda\right).
\]

Its two-field covariance is `-(CD_m)^{-1}` when that inverse exists.
Every zero-mode statement is instead defined by complementary Pfaffian
minors. No pointwise Pfaffian division, fermion projection, determinant
root, extra physical gluino, or source normalization has entered the proofs.
The original even thermal extent gives `Pf(C)=1` on every retained complete
lattice; the toy checker records its own small-matrix orientation explicitly.

## B04: exact full temporal insertion, adjoints and contacts

Proof: [sources20_temporal_forms.md](sources20_temporal_forms.md), sections1–4.

The source norm is a projective norm of the actual gauge-dependent complete
rows, with the factor `mu^(-d/2)` at degree `d`, for fixed `0<mu<=1` and
`m>=mu`. The normalized functional is the original gauge integral and the
original `Z_m`. The factorial-free complete Gram estimate bounds that
functional by the source norm after the gauge integral. Consequently its
reflected pairing is a bounded bilinear/sesquilinear form on the actual
source algebra, not a proposed covariance on a surrogate measure.

The reflection proof retains the original spin matrix `C gamma_4`, the
signed thermal reflection `t -> 1-t`, link reversal, and odd-word order
reversal. I checked the complete kernel argument:

\[
 D_W(U^\theta)=\gamma_4r_\theta D_W(U)^\dagger r_\theta\gamma_4,
 \qquad
 H(U^\theta)=(\mathrm{chir}\gamma_4r_\theta)H(U)
                         (\mathrm{chir}\gamma_4r_\theta).
\]

The latter matrix squares to `-1`, so this is a negative unitary conjugacy.
Oddness of the spectral sign therefore gives the stated overlap reflection.
The congruence

\[
 -(C\gamma_4r_\theta)^T\overline{CD_m(U)}
                  (C\gamma_4r_\theta)=CD_m(U^\theta)
\]

has exactly the minus required by reversing two odd fields in the positive
quadratic exponent. The full determinant and Berezin reversal signs are
one. Haar invariance and the real central plaquette weights finish the
reflection of the normalized functional. Thus Hermiticity includes odd
words and is not limited to the even subalgebra.

The time representation consists of norm-convergent `ell^1(Z^k)` sums of
the actual thermal translates. Every fixed shift is an isometry, including
the fermion parity sign after one complete thermal period. Whole words,
their composition, adjoints and test pairing are all specified before any
positive reconstruction is invoked.

The contact chart is an explicitly invertible map using the already present
mass-one contraction `-C^{-1}`. It is not asserted to be the interacting
covariance or a CAR metric. In the original left-derivative order,

\[
 \partial_b\partial_a(\lambda_a\lambda_b)=1,
 \qquad
 \mathrm{Wick}_{-C^{-1}}[(f\lambda)(g\lambda)]
 =(f\lambda)(g\lambda)-f(-C^{-1})g^T.
\]

The proof gives all partial pairings, the complete degree-four expansion,
the inverse map, and the transported associative whole-word product. Applying
the chart and its inverse returns the original raw polynomial before any
gauge or Berezin integral. Thus every raw saturated minor, both parities and
every physical spin/color are retained. Both directions have the explicit
fixed-degree volume-independent bound

\[
 \sum_{j=0}^{\lfloor q/2\rfloor}
 \frac{q!\,\mu^j}{(q-2j)!2^j j!}.
\]

This is sufficient for the permitted Euclidean implementation: it proves
an exact, norm-controlled whole-word insertion map and every contact, not
merely a map on individual linear fields. These chart contacts do not claim
the physical current-contact renormalization of E03.

## B05: the full normalized massive source bound

Proof: the same source note, equations(6),(6a)–(6c),(18),(21),(31),(32).

The final bound controls the complete normalized time-word and reflected
functional, including all chart contacts:

\[
 |\langle\Theta P\,Q\rangle_m|
 \le\|P\|_\mu\|Q\|_\mu,
 \qquad m\ge\mu>0.
\]

It has no total-volume factor, no Pfaffian normalization loss and no
restriction to a fixed gauge background. Every fixed-degree local
bounded-coefficient polynomial has a finite decomposition with constants
independent of the surrounding spatial volume. Arbitrary finite time words
and their `ell^1` smearings are covered by the same product estimate.

I requested an explicit separate physical-spacing statement during review;
the final proof includes it. A degree-`d` local physical field product has
the exact factor `a^(-3d/2)`, while a sampled four-volume test has row
`a^(5/2) f(ax)` and exact norm

\[
 a^{1/2}\left(a^4\sum_x|f(ax)|^2\right)^{1/2}.
\]

The thermal extent and positive physical spacing are fixed for the
spatial-volume assertion. The algebra exists at `m=0`, but only the already
recorded extensive finite-volume bound is used there. No uniform massless or
ultraviolet estimate is accepted.

## B06: actual common local and overlap-dressed embeddings

Proof: source note section5.

Local source polynomials and their diagonal chart contacts embed identically
into sufficiently large boxes on the same nearby actual gauge links. The
comparison is an identity of insertions; it does not identify normalized
expectations in different boxes.

The proof additionally gives nontrivial approximants for actual
overlap-dressed rows. It uses the existing hopping polynomial `D^{[k]}`
with its proved uniform error

\[
 \|D-D^{[k]}\|\le512(1023/1024)^k.
\]

Its range and gauge-link dependence are bounded by `1+2k`. Full word
telescoping gives `[(1+512(1023/1024)^k)^d-1]` times the explicit row norm
product. The chart bound controls all induced contacts, and the normalized
reflected approximation obeys

\[
\begin{aligned}
 |\langle\Theta P Q\rangle_m-
       \langle\Theta P^{[k]}Q^{[k]}\rangle_m|
 &\le\|P-P^{[k]}\|_\mu\|Q\|_\mu\\
 &\quad+\|P^{[k]}\|_\mu\|Q-Q^{[k]}\|_\mu .
\end{aligned}
\]

The same fixed thermal circle retains all winding/seam signs. Finite marked
rows use the already proved derivative tails. These are actual uniform
source-form approximations, not a single-background kernel estimate.
The original normalized reflected defect is bounded by1 on the unit test
ball but is not shown to tend to zero. Its change under approximation is
controlled by the displayed estimate; its possible nonvanishing is retained.

## C05: exact original Haar fibers and physical Majorana block

Proof: [uv20_exact_blocking.md](uv20_exact_blocking.md), sections1–2.

The factor-three block retains all81 fine sites and all fields. The row
weight `1/9` gives `QQ^dagger=1` and charge compatibility. The physical
mean is exactly `Q lambda/sqrt(3)`, which equals the81-site average
multiplied by `3^(3/2)`.

For every ordered coarse link product the last fine link is solved as
`U_3=(U_1 U_2)^{-1} U_coarse`. The solved edges are distinct. Independent
left/right Haar invariance gives320 free fine links per coarse cell and
unit Jacobian, with normalized reference fibers. The original gauge and
overlap weight stays in those fibers; no cap is reimposed on coarse links.

The actual plus kernel satisfies

\[
 K=3^{-6V_c}
 \exp\!\left[\frac32(\chi-Q\lambda/\sqrt3)^TC
                                  (\chi-Q\lambda/\sqrt3)\right],
 \qquad\int d\chi\,K=1.
\]

The coefficientwise compact/Berezin integral therefore recovers every
original spectator source, including saturated minors and fibers above
rough coarse links. No fine inverse or nonzero vacuum coefficient is used.
I checked the physical field power, link count and orientation separately
from the algebraic finite checker.

## C06: full repeated contacts and actual anomalous axial transport

Proof: blocking note sections3–4.

Successive averages use the actual hierarchical paths and ordered coarse
links. They are not replaced by different straight paths in a curved
background. The accumulated kernel has mean `b^(-1/2)Q_b lambda`, scalar
normalization `c_b^(6V_b)` and covariance `-c_b C^{-1}`, where

\[
 c_1=0,\qquad c_{3b}=\frac13+\frac{c_b}{3},\qquad
 c_b=\frac{1-b^{-1}}2.
\]

The proof includes every pair of retained scales and the full left-placed
odd-source exponential. Its plus source-contact sign is correct because
the field covariance is negative and odd sources anticommute with fields.
Arbitrary original spectators remain inside the fiber; equality is
coefficientwise even when the source-free terminal density is zero.

The microscopic generator is exactly `chir(1-D)`. The blocked current
retains the term involving `Q_b chir D lambda`; it is not replaced by an
unproved bare coarse overlap generator. The fine divergence contains the
index insertion, the massive quadratic breaking and the full ordered source
variation. I checked both the left-Grassmann divergence sign and the plus
kernel identity

\[
 c_b C^{-1}\partial_{\chi_b}K_b
  =(\chi_b-b^{-1/2}Q_b\lambda)K_b.
\]

Berezin integration by parts transports this complete identity through every
non-Gaussian coarse density. The cross-scale source polynomial supplies its
intermediate-scale contacts. No higher degree, anomaly or field-dependent
insertion is dropped.

## C10: complete joint norm and the actual conditional map

Proof: [uv20_joint_density_norm.md](uv20_joint_density_norm.md).

The exterior decomposition norm includes the scalar coefficient, every
generated degree, all gauge dependence, and source tags. Concatenating
decompositions proves its product inequality. The covariance compression
and Pfaffian determinant identity give a factorial-free contraction bound,
which proves the stated mean-plus-noise operator bound on the same norm.

The normalized auxiliary reference is exactly

\[
 2^{-6V}d\lambda\,e^{+\lambda^TC\lambda},
 \qquad\langle\lambda\lambda^T\rangle=-C^{-1}/2.
\]

It factors the original measure rather than replacing it. Under the actual
block it is stationary, and its fine conditional mean/covariance are

\[
 Q^\dagger\chi/\sqrt3,
 \qquad-(1/2-Q^\dagger Q/6)C^{-1}.
\]

The radius2 condition is strict by the exact rational comparisons
`2/sqrt(3)<6/5`, `1/sqrt(2)<3/4`, `39/20<2`. The conditional fermion
integration and probability-Haar fibers therefore contract this norm.
The proof acts on the actual full relative density, with its original
gauge weight and source factors retained.

The explicit actual density bound contains

\[
 \exp\!\left[
 \{6\log2+6\beta-12+24(2-m)\}V
 +2\sum_j\rho_j\sup_U\|F_j(U)\|_2\right].
\]

The gauge factor follows from `f<=e^{-1}`, `w<=e^{-2}`, and all6V
plaquettes. The fermion trace-norm estimate uses all12V modes. The
extensive loss and its factor81 per step are displayed explicitly.
Physical mean rescalings and sampled source powers are also explicit.
Zero scalar coefficients, singular physical propagators and the full rough
coarse image are allowed throughout. This is not a small-polymer estimate,
a critical trajectory theorem or an arbitrary-depth normalized source bound.

## Independent replay and primary-source check

I read both complete checkers before replaying them, then executed:

```text
python n1/research/overlap_adjoint_20261205/sources20_temporal_check.py --output n1/research/overlap_adjoint_20261205/review20_sources_replay.json
python n1/research/overlap_adjoint_20261205/uv20_exact_blocking_check.py --output n1/research/overlap_adjoint_20261205/review20_uv_replay.json
```

Both exit codes were0 on the frozen versions. The source replay passed31
exact checks, including the actual192-coordinate interacting thermal Wilson
and positive-action reflection identities, plus complete eight-variable
contact/inverse/saturation controls. An initial Python/SymPy Boolean-index
conversion error was fixed before this successful replay; it did not alter
the analytic theorem. The overlap reflection itself follows analytically
by functional calculus, not by a sampled matrix-sign computation.

The blocking replay passed4408 exact identities across62592 coefficient
slots. It tests a genuinely rectangular coisometric average, all256 fine
spectators at each of three masses, plus-exponent complete source transport,
the full axial current/divergence, singular saturated controls, complete
intermediate odd-source contacts, conditional covariance and noncommuting
ordered SU(2)-subgroup fibers. Its small matrices are labeled algebraic
controls. The81-site geometry, continuous Haar theorem and all-volume norm
are established in the analytic proof, not by extrapolating these controls.

I separately fetched and read the complete pinned donor `Fock/Rows.lean`,
`Fock/Semig.lean` and `Ave/Home.lean`. Their reported Git blob identities
match the source manifest. `put_row`/`take_row` concern full exterior
coordinates; `dg_skew` gives the trace-minus-transposed-generator identity;
`Effect.state`, `Effect.atFiber` and `Effect.assemblyV` retain actual
non-Gaussian assembly obligations. None proves adjoint positivity or an
SU(5)-to-adjoint transfer. The present proofs establish their stated finite
counterparts directly. No complete donor build was performed.

The separate [primary-source scope note](review20_primary_source_scope.md)
retains the interacting domain-wall/Pauli–Villars reflection obstacle and
awards no B02 point. Neither free overlap reflection positivity nor positive
pure-gauge transfer is silently promoted to the full interacting Majorana
measure.

**Signed:** ChatGPT GPT-6 Astra Pro `/root/overlap_review20`, under Li Botao.
