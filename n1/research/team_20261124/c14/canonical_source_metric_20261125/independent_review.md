# Independent review of the exact canonical source metric

Human operator: Li Botao. AI reviewer: ChatGPT GPT-6 Astra Pro,
agent `quartic_full_space_review`. Author of the reviewed derivation:
agent `milestone_route_audit`. Date: 2026-11-24 (America/Los_Angeles).
Task: bounded C14 source estimate, Issue #14.
Canonical research input: `a573a6a4aab8412655530317e6e4fae2dac7e617`.

**Decision: accepted at its stated source scope, with no C14 completion credit.**
The new exact source metric, improved constants, and physical scalar
operator-norm obstruction are valid. The physical smearing class was already
controlled by the pinned stage-35 theorem; this result improves its constant
and supplies the new scalar obstruction.

## Reviewed bytes and independent checks

| File | Git blob |
|---|---|
| Author's `proof.md` | `91f50ab3b1ba57f35e02bda2ca5e8f23baaf2db9` |
| Author's `verify_transfer_car.py` | `176aec802f64ad0558debf3880ee862143e80fb6` |
| Author's `certificate.json` | `e497ce759780448fe135f1a3682219f0ac510045` |
| Reviewer's `verify_transfer_complex.py` | `bd89b8afd066d950e423d9e7ff4f4eaaee3b7939` |

The author files were reviewed under
`review_ledger/transfer_c14/`; the independent replay is under
`review_fullspace/`. These are preparation paths, not repository citations.

I read the exact source map and conjugation formulas in
`source_transfer_theorem.md` at
`dca73e7869c364b5a1a712f1da1ce65a6974ef6a`,
the Majorana spinor conventions in `all_slab_majorana_transfer.md` at
`11cdc3207decc85fb4fb053057bf122dde6e9be2`,
the original normalization in `current_and_ward.md` at
`8dacbdc8b7edef99362347318f66de3fa810fbcd`,
and the previous physical smearing theorem
`physical_resolution_transfer_bound.md` at
`255e23b6e4dfc9ea0522f70b12f82e95eaeb534a`.
The frozen C14 acceptance remains broader than the present result.

## Spinor normalization and exact operator metric

The inherited coherent change
\(\psi=v\), \(\bar\psi=u^T\epsilon\) is invertible on the entire original
four-component Majorana field. Since \(\epsilon\) is unitary as a
two-spinor matrix, this change preserves the full row's Euclidean norm.
The six complex canonical modes per spatial site represent all original
Majorana and adjoint-color positions.

The original field normalization
\(\lambda=\sqrt{2\kappa}\,\chi\) cancels exactly the linear source-map factor
\((2\kappa)^{-1/2}\). No additional mass, field, or determinant
normalization is silently changed.

Inverting the ordered triangular factors gives
\((S^{-1})_{11}=M\), while \(S_{22}=M^T\). The block index here labels the
annihilation and creation positions in the inherited full linear-operator
column; it does not select a subset of physical modes. The mixed source
coefficient inner product vanishes because the product of the two positive
inverse square roots is the identity and its off-diagonal block is zero.
Thus the complete source Gram matrix is exactly

\[
 \begin{pmatrix}M&0\\0&M^T\end{pmatrix}.
\]

This establishes the claimed anticommutator matrix without requiring the
twelve Euclidean Majorana source components to be independent annihilators.
Only the six transformed annihilators mutually anticommute; their adjoints
have the stated nonzero cross anticommutator.

The actual shift bounds give

\[
 M^{-1}=(m+4)I-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger),
 \qquad
 (m+1)I\le M^{-1}\le(m+7)I.
\]

Consequently the original full-row operator satisfies

\[
 \|\widehat{h\lambda}\|
 \le\frac{\|h\|_2}{\sqrt{m+1}},\qquad m>-1.
\]

At \(m=0\) its constant is one; on the common interval
\(|m|\le1/2592\) it is at most \(\sqrt{2592/2591}\).
The proof works for every gauge configuration and does not use a ratio of
absolute and signed partition functions.

## Coincident insertions and physical normalization

The exact source map is not multiplicative on coincident full Majorana
fields. The author's proof correctly expands the coherent halves, performs
all Grassmann reordering first, and maps the resulting polynomial as a whole.
The factor \(2^{r/2}\) in the coincident bound is the explicit cost of the
two coherent half-row norms. All contact terms remain present.

For gauge-invariant insertions whose gauge coefficients depend only on their
own spatial slice, each mapped operator preserves the physical Hilbert
space. The existing positive-transfer trace identity and its Schatten
inequality then have the same physical partition function in numerator
normalization and denominator. This argument remains valid when individual
background Pfaffians have either sign or vanish.

The physical spacing factors are correct:
a spacetime source has dimensionless row \(a^{5/2}f\), whose norm at one time
is \(a(a^3\sum_x\|f\|^2)^{1/2}\). The time absolute sum therefore gives
the declared physical test norm without a new inverse spacing factor.
This is the prior stage-35 source class with improved constants, not a
theorem for arbitrary gauge histories, retained-gauge conditioning, or
fine composite insertions.

## Scalar obstruction on the actual physical Hilbert space

The spinor identity
\(\chi^TC\chi/2=\bar\psi\psi\) fixes both the complete scalar insertion
and its sign. Its source image is the negative of the sum of every
transformed annihilator times its adjoint, in the order stated in the
draft. The anticommutator identity bounds the corresponding positive
operator above by \((\operatorname{Tr}M)I\).

The normalized section proportional to
\(F_\kappa(U)^{-1/2}|0\rangle\) is annihilated by all transformed
annihilators and attains this eigenvalue. It is gauge covariant because the
empty state is invariant and the complete density transforms covariantly.
It is continuous and nonzero at every configuration in the open mass
domain. Gauge-invariant scalar localization therefore proves that the
physical multiplication-operator norm equals
\(\max_U\operatorname{Tr}M(U)\), not merely a norm on a colored auxiliary
space.

All \(6V_s\) modes occur in the trace. Thus

\[
 \frac{6V_s}{m+7}
 \le
 \left\|
 \widehat{a^3\sum_x\lambda_{\rm phys}(x)^TC\lambda_{\rm phys}(x)/2}
 \right\|_{\rm physical}
 \le\frac{6V_s}{m+1}.
\]

The reviewer suggested the further scalar-counterterm sharpening, which the
author incorporated in the reviewed bytes. The normalized section
proportional to \(F_\kappa(U)^{1/2}|\mathrm{filled}\rangle\) supplies the
other spectral endpoint. The filled state is gauge invariant because the
adjoint gauge action has determinant one. Any scalar identity shift leaves
spectral diameter \(\operatorname{Tr}M\), so even a gauge-dependent
gauge-invariant scalar subtraction leaves norm at least

\[
 \frac{3V_s}{m+7}.
\]

This is an operator-norm obstruction over all physical states. It is not a
lower bound on a particular thermal expectation and does not exclude
energy-domain or distributional renormalization.

## Replays actually executed

I ran the author's `verify_transfer_car.py`; it exited with status zero and
internally compared its result exactly with `certificate.json`.

I separately constructed the complete two-mode Fock matrices with

\[
 M=\begin{pmatrix}5/4&3/4\\3/4&5/4\end{pmatrix},
 \qquad
 P=\begin{pmatrix}0&3i/2\\-3i/2&0\end{pmatrix},
 \qquad MP\ne PM.
\]

This independently checks the complex adjoints and noncommuting factors,
which the author's real diagonal example does not exercise. The replay
verifies the full source Gram matrix, all annihilator anticommutators, and
the exact positive scalar spectrum

\[
 \{0,1/2,2,5/2\}.
\]

The transformed empty and filled sections have eigenvalues \(5/2\) and
zero. The independent command was

```sh
python3 -I -B review_fullspace/verify_transfer_complex.py
```

Both finite replays use exact rational and square-root arithmetic. They
verify the finite algebra they execute; the complete Wilson and physical
domain claims rest on the displayed general proof and its pinned sources.

## Remaining C14 scope

The result does not control arbitrary time-dependent gauge transports,
charged intermediate sectors, a fixed retained-gauge denominator, the full
conditional absolute source norm, or all physically rescaled composite
fields. It supplies no interacting critical mass or convergence theorem.
Those limitations are correctly retained in the draft, so C14 remains
partial and the Wilson score is unchanged.

