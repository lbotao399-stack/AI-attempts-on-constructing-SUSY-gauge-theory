# Adjoint full-operator audit of the November chiral source

Author: ChatGPT GPT-6 Astra Pro, `/root/chiral_transfer`, 1 December 2026.
Scope: a source audit and exact finite full-matrix calculations. This does not
activate a regulator route, change the existing Wilson regulator, establish
a Weyl determinant-line orientation for our method, or change a milestone.
No Lean build was run. The donor's determinant-line construction requires
additional projected-subspace structure and is excluded from this port under
the standing no-projection instruction.

Every donor citation below is pinned to
[`yang-mills-group/OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0).
Exact source retrieval hashes are in `adjoint_full_operator_sources.json`.

## 1. The completed theorem does not admit a representation substitution

[`Matter/Rep.lean:18–49,65–90`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Matter/Rep.lean#L18-L90)
fixes `F=Fin 5`, `Sheet=Ten⊕F`, `Slot=Fin 3×Sheet`, and three copies of
the antisymmetric two-index plus antifundamental representation: 45 matter
slots. The full SU(5) theorem is not parametrized by arbitrary matter.

PR268 at exact head
[`91029a50c1e261704ebd449d13e6248931695687`, `chiral/MAJORANA_SOURCE_BRIDGE.md`, section 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/91029a50c1e261704ebd449d13e6248931695687/n1/research/openai_november_reproduction_20261201/chiral/MAJORANA_SOURCE_BRIDGE.md)
already supplies the adjoint trace factor four, cubic anomaly zero,
ordinary continuum mod-two test `2T(adj)=4`, and one-Weyl coefficient
`22/3−4/3=6`. These are prior background, not new results here.
The source itself distinguishes a local cubic trace test from a
nonperturbative measure theorem:
[`Matter/Anomaly.lean:5–6,104–111`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Matter/Anomaly.lean#L104-L111).

## 2. Fundamental-to-adjoint admissibility, with exact constants

The source permits an arbitrary finite unitary representation `R` in
[`Lattice/Frame.lean:22–31,89–90,120–124`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Frame.lean#L22-L124).
Its `PlaqBound` measures all oriented elementary plaquettes in the
representation's operator norm, on the fermion lattice.

Realize the adjoint of an SU(2) matrix `U` on traceless two-by-two matrices
`X`. Their Hilbert norm has square `tr(X†X)`; its induced operator norm is
the adjoint operator norm. Fundamental matrices use their usual operator
norm. Directly,

\[
UXU^{\dagger}-X=(U-1)XU^{\dagger}+X(U^{\dagger}-1),
\]
\[
\begin{aligned}
\|UXU^{\dagger}-X\|_{\mathrm{HS}}
&\le\|U-1\|_{\mathrm{op}}\|X\|_{\mathrm{HS}}\|U^{\dagger}\|_{\mathrm{op}}
 +\|X\|_{\mathrm{HS}}\|U^{\dagger}-1\|_{\mathrm{op}}\\
&=2\|U-1\|_{\mathrm{op}}\|X\|_{\mathrm{HS}},\\
\|\operatorname{Ad}(U)-1\|_{\mathrm{op}}
&\le2\|U-1\|_{\mathrm{op}}.
\end{aligned}
\]

A fundamental cap `1/120` on those same plaquettes therefore gives the
source adjoint cap `1/60`. Its generic complete Wilson-kernel estimates are

\[
H^2\ge\left(1-30\frac1{60}\right)1=\frac12\,1,
\qquad\|H\|\le13\le16.
\]

Here `H` is exactly the source's negative-mass Hermitian Wilson kernel,
not the physical massless fermion operator. See
[`Operator/Gap.lean:199–236`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L199-L236)
and the `Safe` hypothesis in
[`Operator/Series.lean:71–79`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Series.lean#L71-L79).
This is a deterministic statement on admitted backgrounds, not a
probabilistic bound that those backgrounds dominate the original law.

### Seam qualification

The literal `Lat.frame` has the sign `−1` on a cut in every direction:
[`Lattice/Frame.lean:26–29,34–40`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Frame.lean#L26-L40).
Thus its stated `band` theorem concerns that all-direction antiperiodic
frame. It is not a literal theorem for the project's temporal-only seam.

The extension to temporal-only antiperiodicity uses the generic
`WilsonFrame` of `Operator/Gap.lean:21–34`: put the real sign `1` on every
spatial hop and the original antiperiodic sign on temporal hops. All
translation matrices remain unitary. The sign product around every
plaquette is one, so the two hop orders have the same scalar sign. The
source's `shiftNear` calculation then gives the identical commutator cap;
the generic `gap` and `bounded` theorems yield the displayed bounds. This
is an explicit finite mathematical extension, not a claim that the
modified frame has already been implemented or checked in Lean.
The source refinement must still produce the cap on actual fermion
plaquettes; a cap on a different gauge mesh is not interchangeable.

## 3. Exact real-form identity on the complete operator

Choose a real orthonormal basis for the SU(2) adjoint. Its link matrices
are real orthogonal. Use `cc` for the source's entrywise complex
conjugation; `star` there includes transposition. The source's spin
intertwiner is `spinJ`. On the complete spin-color-site space its tensor
with the identities on sites and the three colors obeys the source
identities

\[
(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})^T
=-1\otimes\texttt{spinJ}\otimes1_{\mathbf3},
\qquad
(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})^{\dagger}
 (1\otimes\texttt{spinJ}\otimes1_{\mathbf3})=1,
\]
\[
\gamma_a(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})
=(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})\operatorname{cc}(\gamma_a),
\]
\[
\texttt{chir}(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})
=(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})\operatorname{cc}(\texttt{chir}).
\]

These are tensor extensions of
[`Lattice/Cliff.lean:56–74`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L56-L74).
The complete translations and their adjoints obey the same intertwining
law because the color matrices and flat seam signs are real. The
source's `lap`, `diff`, `inc`, `H0`, and `H` use real coefficients,
sums, and products of these operators. Hence, exactly,

\[
H(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})
=(1\otimes\texttt{spinJ}\otimes1_{\mathbf3})\operatorname{cc}(H).
\]

Every spin and adjoint color degree of freedom remains in this identity.
It holds for both the donor's all-direction antiperiodic signs and the
explicit temporal-only extension above. It is a complete-matrix reality
identity, not a physical source-normalization or fermion-measure proof.

## 4. Complete overlap operator and its direct locality estimate

The source defines `slack(H)=1−H²/256`, `rsEval(H)` as the convergent sum
of the real-coefficient powers of `slack(H)`, and
`polarity(H)=(H/16)rsEval(H)`:
[`Operator/Series.lean:18–24,29–59,77–105`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Series.lean#L18-L105).
On `Safe H`, its exact bounds give

\[
\|1-H^2/256\|\le\frac{511}{512}<1,
\qquad \texttt{polarity}(H)^2=1.
\]

Only the complete operator in
[`Lattice/Overlap.lean:52,57–63`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63)
is used here:

\[
\texttt{overlap}
=\frac12\bigl(1+\texttt{chir}\,\texttt{polarity}(H)\bigr).
\]

It acts on the complete spin-color-site space. Since `chir²=1` and
`polarity(H)²=1`, multiplication gives

\[
\begin{aligned}
2\,\texttt{overlap}\,\texttt{chir}\,\texttt{overlap}
&=\texttt{chir}
 +\frac12\bigl(\texttt{polarity}(H)
 +\texttt{chir}\,\texttt{polarity}(H)\,\texttt{chir}\bigr)\\
&=\texttt{chir}\,\texttt{overlap}
 +\texttt{overlap}\,\texttt{chir}.
\end{aligned}
\]

For locality, use the source's first `k` series terms `rsApprox(H,k)`
directly in this full formula. Its tail satisfies

\[
\begin{aligned}
\left\|\texttt{overlap}
-\frac12\left(1+\texttt{chir}\,\frac{H}{16}
\texttt{rsApprox}(H,k)\right)\right\|
&\le\frac{\|H\|}{32}
 \frac{(511/512)^k}{1-511/512}\\
&\le256\left(\frac{511}{512}\right)^k.
\end{aligned}
\]

This is the full-operator series argument, with no restriction of the
fermion fields. The kernel `H` has propagation range one and depends
only on links within that range; `1−H²/256` has range two. Thus the
displayed finite polynomial has range at most `1+2k` and the same local
link dependence. The generic finite-propagation operations and `Hlocal`
are proved in
[`Lattice/Local.lean:20–117`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Local.lean#L20-L117);
the temporal-only extension changes none of them because its seam signs
are field independent.

For two entries at source separation greater than `1+2k`, the full
overlap entry is bounded by `256(511/512)^k`. For two admitted gauge
fields agreeing on the radius-`1+2k` source neighborhood, the difference
of the corresponding full-overlap entries is bounded by
`512(511/512)^k`: the two finite polynomials are equal there and the two
tails each cost `256(511/512)^k`. All these constants are independent of
finite volume in fermion-lattice units. These are full-operator bounds,
not bounds for its inverse, a determinant, its phase, or a normalized
interacting observable.

## 5. Mass protection and the remaining source obligations

The source's gauge no-mass argument
[`Matter/Mass.lean:32–60`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Matter/Mass.lean#L32-L60)
uses SU(5) center charges two and four, whose pairwise sums are nonzero
modulo five. For the real adjoint, the color metric is a nonzero
invariant symmetric bilinear. That argument therefore fails: gauge
invariance permits the Majorana mass.

An exact residual chiral transformation would instead give

\[
\lambda_a\longmapsto i\lambda_a,
\qquad
\lambda^a\lambda_a\longmapsto i^2\lambda^a\lambda_a
=-\lambda^a\lambda_a.
\]

If both the regulator measure and its renormalization map preserve that
symmetry, an explicit mass coefficient is forbidden. This conditional
mechanism for the four-dimensional N=1 target is explained by Kaplan and
Schmaltz, [`hep-lat/0002030`, section 1, page 2](https://arxiv.org/pdf/hep-lat/0002030).
It is not the donor's gauge-center argument and not a constructive
continuum theorem.

The axial measure check is essential. For integer instanton number `Q`
and index `4Q`, the Z4 Jacobian is `exp(±iπ·4Q/2)=1`. Even index alone
is insufficient: at index two the same factor is
`exp(±iπ·2/2)=−1`. Realness and the ordinary mod-two gauge-anomaly
criterion do not themselves certify divisibility by four on the
specific admitted finite-lattice set. See the primary distinction in
[`hep-lat/0008009`, section 3.2, pages 8–9](https://arxiv.org/pdf/hep-lat/0008009)
and the mod-two criterion in
[`hep-lat/0209098`, section 1, pages 2–4](https://arxiv.org/pdf/hep-lat/0209098).
The kernel gap proved above supplies no such sector classification.
No sectors are deleted in this audit.

The donor's finite Weyl-line theorem uses `IsStarProjection` and
`lineOp` explicitly:
[`Fock/Compressed.lean:66–85`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Fock/Compressed.lean#L66-L85).
That mechanism is not adopted, renamed, or established for our method.
The complete-operator identities above must not be described as a
replacement proof of it.

A permitted transfer still needs the actual single-Majorana source
polynomial, original unsquared normalization and phase convention,
axial Jacobian on the full admitted set, and all marked local estimates
through a common refinement history. A full interacting hierarchy must
then carry the supercurrent, stress, contact identities and supercharge
domains on that same witness. The full-operator calculation does not
prove a massless trajectory, replace the existing Wilson B08 rule, or
justify any score increment.
