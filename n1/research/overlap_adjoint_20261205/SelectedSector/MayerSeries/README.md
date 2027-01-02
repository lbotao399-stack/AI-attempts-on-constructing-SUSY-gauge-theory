# The normalized affine integral as a convergent series of finite selections

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/d9cd5839832abd0b43afb7dbeb679ab37b23035c) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fdc0298019b31eb38622203b4c16f8eff275fc45) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The [native signed terms](../RatioWords/README.md) are summed over all finite subsets, with no length cutoff and no disjoint-endpoint hypothesis. [Actual](Actual.lean) derives [Stage](Band.lean) on the admitted tagged sector. The Gaussian coordinates and denominator are those of [ActiveLaw](../ActiveLaw/README.md).

## Checked calculation

[Roster](Roster.lean) gives an exact bijection between labels and a disjoint union of linear endpoints and pairs of endpoints with nonempty ordered paths. Every intermediate coordinate is kept, including repetitions. [Mass](Mass.lean) sums the square-root prices $x_\gamma$ on a finite endpoint set $I$, using both occurrences for a repeated end. For the physical covariance ceiling $K>0$,

$$
\sum_{\substack{\gamma\\\mathrm{ratio\ labels}}}x_\gamma\le |I|/(32K).
$$

[Absolute](Absolute.lean) and [Identity](Identity.lean) justify the unordered sum over the exponents $\phi_\gamma(z)$ and the cofinal powersets for the Mayer factors. With $Y$ any finite selection of distinct labels,

$$
\sum_{\substack{Y\\\mathrm{finite\ selections}}}
  \prod_{\gamma\in Y}(e^{\phi_\gamma(z)}-1)
=\exp\left(\sum_{\substack{\gamma\\\mathrm{ratio\ labels}}}\phi_\gamma(z)\right).
$$

The empty selection contributes one. For $u\ge0$, [AbsoluteIntegral](AbsoluteIntegral.lean) bounds the sum of absolute integrals after multiplying each term by $u^{|Y|}$ and inserting a common $h$ under the principal Gaussian. The bound is

$$
\exp\!\left(u e^{2+8K}|I|/(32K)\right)\|h\|_{4/3}.
$$

[Affine](Affine.lean) and [Inserted](Inserted.lean) restore the constant exponential of the selected affine energy at the window mean, with its original negative sign and $g^{-2}$ factor. For $u\ge1$, [Truncation](Truncation.lean) gives the same bound including this constant, divided by $u^n$ for $|Y|\ge n$. Internal path lengths remain unrestricted. [Selection](Selection.lean) integrates each fibre of an arbitrary function of the finite selection and proves that regrouping cannot increase total variation.

At $\beta=g^{-2}$, [Expectation](Expectation.lean) proves that the denominator series is real and strictly positive, with its exact determinant ratio. [Normalized](Normalized.lean) gives the original normalized affine integral as the quotient of the two absolutely convergent series for every strongly measurable complex observable whose translated value belongs to $L^{4/3}$ of the active Gaussian.

## Scope

The global estimate grows with volume. It does not prove the complete-support estimate (10.25), derivatives, a uniform connected expansion, or the all-depth interacting hierarchy. The next step is to sum the literal owner and Wick payloads using the finite-component estimate, including complex parameter and rare-event prices. No score change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MayerSeries
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,158 upstream and 19 local modules use 101 library imports. Replay counted 10,274 constants, 4,766 named roots including 44 local, and 47 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `c964396365ee22ab0bfe7cf289e1bafacc5731fc3c14dc99f7dc12ef4844ff4a`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
