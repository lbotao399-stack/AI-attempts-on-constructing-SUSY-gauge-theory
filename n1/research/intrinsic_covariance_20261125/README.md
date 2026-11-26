# Intrinsic linear covariance and complete local mass sources

25 November 2026. [Issue #92](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/92),
a bounded continuation of [#72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).
Human operator: Li Botao. Research and separately attributed AI review:
ChatGPT GPT-6 Astra Pro.
Input `8316bf4e302d1e3c734f433907e174c983628666`.

This packet closes the **global-flat-chart restriction on the linear
grouped reference covariance** left in the merged stage45 source proof.
It also proves a complete, same-measure local scalar-mass source bound
for the physical thermal Wilson theory. These are different theorems:
the first is conditional on an intrinsic history domain; the second
integrates the original physical measure.

The accepted Wilson score remains **40/100**. Neither result supplies
the complete interacting C14/C15 estimate or the B08 critical trajectory.
The frozen 75 criteria, all route states and all score files are unchanged.

## 1. The new intrinsic covariance theorem

Keep every actual gauge field in the group, the original full Majorana
field, the normalized block and the source convention. The starting
free reference is `D_b`, with `b=3^j`, and the group size is `L=3^k`.
The existing exact matrices are

\[
Q_{\rm history}=Q_3(U_{k-1})\cdots Q_3(U_0),\qquad
\mathcal A=D_b^{\rm cov}(U_0)
       +\frac2{L-1}Q_{\rm history}^{\dagger}Q_{\rm history}.
\]

Let `epsilon_*` be at most the explicit positive constant in
[the theorem, equation (33)](intrinsic_linear_covariance.md).
The complete intrinsic domain is

\[
\|I-U_{0,p}\|\le\frac{\varepsilon_*}{L^2},
\]
\[
\left\|U_{t+1}(x,\mu)
 -U_t(3x,\mu)U_t(3x+\widehat\mu,\mu)
                     U_t(3x+2\widehat\mu,\mu)\right\|
\le\frac{\varepsilon_*9^t}{L^2}.
\]

On this domain, for every starting depth and every compatible finite
torus, including its original thermal spin signs and arbitrary compact
holonomies,

\[
\boxed{\quad
\|\mathcal A^{-1}\|\le654L,\qquad
\left\|\frac{2\sqrt L}{L-1}\mathcal A^{-1}
                     Q_{\rm history}^{\dagger}\right\|
\le1962\sqrt L .\quad}
\]

The proof uses full-operator singular values, local tree gauges on the
integer cover, an exact fine-coordinate partition and the complete
commutator. It does not restrict a flat inverse to a finite box.
All long paths are summed; no winding or internal field component is
discarded. The interlevel errors have the exact total lift cost

\[
\frac{32\varepsilon_*}{(L-1)L^2}
\sum_{s=0}^{k-2}(3^{k-1-s}-1)9^s
=\frac{4\varepsilon_*(L-3)}{3L^2}.
\]

At the original physical resolution `R=aL`, the two domain thresholds
are exactly `epsilon_* a^2/R^2` and
`epsilon_* (3^t a)^2/R^2`. The condition therefore allows errors at
the squared spacing of each intermediate level. It is an explicit
conditional domain; its probability under the interacting history law
is not asserted.

## 2. The original source factor has no additional cutoff power

Use the source theorem's complete rows, radii and norm:
`||F_i(a)||_2<=sqrt(a) u_i`,
`U_source=sum_i rho_i u_i`, terminal C10 field radius `h`, and
`R=aL`. For the complete original Gaussian source exponential,

\[
\left\|\exp\left[
\eta^TF\mathcal M\chi
-\tfrac12\eta^TF\mathcal A^{-1}C^{-1}F^T\eta\right]\right\|_{h,\rho}
\le
\exp\left[1962h\sqrt R\,U_{\rm source}
                    +327R\,U_{\rm source}^{2}\right].
\]

The absence of an additional cutoff power holds at fixed physical
resolution `R` and fixed terminal C10 field radius `h`. Whether the
interacting iteration admits and preserves this `h` remains an open
next-input obligation.

Every source degree and contact is retained. The conditional Pfaffian,
scalar block normalization and remaining interaction are exact separate
factors; this displayed estimate does not bound them.

The same argument gives a signed **current reference** mass interval
`|m|<=1/(1308L)`. The [complex extension](complex_mass_locality.md)
gives simultaneous complex links and reference mass with inverse bound
`1308L`, and the complete spatial decay bound
`2616L exp(-vartheta dist(x,y))` at its stated positive exponent.
The stronger rooted background-Taylor norm is not inferred from
holomorphy or from this matrix-entry decay.

## 3. A separate physical local mass-source theorem

For the actual thermal Wilson theory at any real `m>-1`, shift the
original scalar mass by `delta_y` at finitely many spacetime sites,
without changing the normalization or temporal overlap. With
`0<=k_y<=6`, the complete polynomial obeys

\[
\boxed{\quad
\left|[\prod_y\delta_y^{k_y}]
               \frac{Z(m+\delta)}{Z(m)}\right|
\le\prod_y {6\choose k_y}(1+m)^{-k_y} .\quad}
\]

Consequently, for every collection of nonnegative radii,

\[
\sum_{(k_y)}\left(\prod_y r_y^{k_y}\right)
\left|[\prod_y\delta_y^{k_y}]
              \frac{Z(m+\delta)}{Z(m)}\right|
\le\prod_y\left(1+\frac{r_y}{1+m}\right)^6 .
\]

The six pairs at each site are exactly the twelve original Majorana
generators. The proof keeps their saturated coefficient, the physical
Gauss projection and noncommuting temporal insertions. Schatten
Holder bounds the actual signed normalized trace; no absolute-Pfaffian
replacement is made. The result extends the existing controlled
slice/projective fermion-source algebra with all coincident contacts.

For `s` marked sites the normalized partition has no zero when the
common complex radius is strictly below
`(1+m)(2^(1/(6s))-1)`. The dependence on `s` is essential. For a
physical scalar source `delta_y=a j(ay)`, the explicit envelope still
contains `6(a^4 sum_y|j(ay)|)/[(1+m)a^3]`. This is not a
renormalized scalar-composite estimate at fixed physical support.

The derivation credits the earlier mass-polynomial work in PR #75
to Claude Code, and uses immutable pins for the original transfer
and full-source maps. See [local_mass_sources.md](local_mass_sources.md).

## 4. What remains between 40 and a complete physical step

| Interface | What this packet supplies | Remaining mathematical estimate |
|---|---|---|
| Intrinsic conditional covariance | Full inverse linear in `L`, natural interlevel error weights, arbitrary holonomy and volume | Source-weighted contribution of the complementary histories |
| Original Gaussian sources | Complete C10 source factor at fixed `R` and fixed terminal `h` | Admission and preservation of `h`; actual interacting density, Pfaffian and signed normalizer in the required source norm |
| Local scalar-mass sources | Full physical binomial coefficient and complex-source bounds | Uniform physical Ward denominator/transversality and composite renormalization |
| Complex reference/locality | Explicit joint neighborhood and full inverse spatial decay | Rooted background-Taylor coefficient sums and actual next-input interaction membership |

The larger intrinsic domain does not inherit the old canonical mean-row
bound below `1/16`; the new Hilbert mean bound has a different norm.
The side-three counterexample in PR #87 is preserved. Mixed rough-history
joining, scalar energy compensation, critical tuning and the continuum
construction remain separate obligations. No change to the regulator or
completion criterion is used to create credit.

## 5. Proofs, review and reproducibility

| Claim | Derivation | Separate AI review |
|---|---|---|
| Full local gauge/history comparison and finite quotient | [Geometry](intrinsic_geometry.md) | [Covariance scope review](reviews/covariance_scope_review.md) |
| Partition, complete singular bound and physical source scaling | [Covariance](intrinsic_linear_covariance.md) | [Covariance scope review](reviews/covariance_scope_review.md) |
| Complex mass/link domain and spatial decay | [Complex extension](complex_mass_locality.md) | [Covariance scope review](reviews/covariance_scope_review.md) |
| Complete physical local mass-source coefficients | [Mass sources](local_mass_sources.md) | [Mass-source scope review](reviews/mass_source_scope_review.md) |

From the repository root:

```sh
python3 -I -B n1/research/intrinsic_covariance_20261125/verify_intrinsic_covariance.py
python3 -I -B n1/research/intrinsic_covariance_20261125/verify_local_mass_sources.py
```

The first program uses exact integers and rational numbers for the
partition, path reorderings, all cell endpoints, weighted history sums
and constant budgets. The second keeps all 64 Fock states of a complete
six-mode specimen and all 64 mass-source coefficient matrices, including
nonzero pairing and saturation. That specimen is an algebraic check,
not a substitute gauge theory.

[verification_manifest.json](verification_manifest.json) records the
executed commands, runtime versions, results and source hashes. The
written proofs establish the stated analytic uniformities. The reviews
are separately attributed internal AI reviews; no external human
refereeing or proof-assistant certification is claimed.

The [work packet](work_packet.md) records the exact base, file scope,
attribution, scientific boundaries and next handoff.
