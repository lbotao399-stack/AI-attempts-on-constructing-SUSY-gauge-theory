# Independent AI scope review: intrinsic covariance and complex locality

25 November 2026. Human operator: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT GPT-6 Astra Pro, delegated `ward_research` agent.
Issue #92; input `8316bf4e302d1e3c734f433907e174c983628666`.

**Decision:** accept the stated conditional operator and original Gaussian
source estimates as bounded research evidence. They do not complete C14,
C15, or B08, and imply no score change. This is a distinct AI mathematical
review, not external human refereeing or proof-assistant certification.

## 1. Attribution and files reviewed

The geometry was authored by `bottleneck_audit`, the localization theorem
and finite verifier by `closure_research`, and the complex-link/mass
extension by `/root`. I did not author those derivations. My requested
clarification that the complex source-factor bound leaves its conditional
Pfaffian and scalar normalization outside the bound was applied before
this review was finalized.

I authored the separate `local_mass_sources.md` contribution. That file
and its verifier are **excluded** from this review; their acceptance
requires the separately attributed mass-source reviewer.

Reviewed SHA-256 values:

| File | SHA-256 |
|---|---|
| `intrinsic_geometry.md` | `90464bb9158a25c5549ff46291c3ba76a985c8682a702d6a7f36a66a19df69d9` |
| `intrinsic_linear_covariance.md` | `90e061baac9d382bef7e91ff7b977a9e3beb4a075e674006470d85af42c691ba` |
| `complex_mass_locality.md` | `99fbd44eee81b8736be5d0daa7c6d8bf1339ca57e97aa9d88dd2ddca79c7fbd1` |
| `verify_intrinsic_covariance.py` | `2f0e6d2fdd1c0557af4394bf1226a6e47b162f587d7cfbbfed3ee4acf14f0b02` |

The imported flat inverse bound, full covariant kernel, and quotient
lemma were checked against the canonical input files
`stage45_20261124/sources/grouped_covariance_and_original_sources.md`,
`stage35_followup_20261124/gauge/curved_fermion_reference.md`, and
`stage35_followup_20261124/gauge/cover_quotient_gap.md`. The review uses
their existing exact free-family and physical-kernel statements. It
does not independently rebuild the earlier free-family construction.

## 2. Complete local gauge comparison

Appending either orientation of an edge to the coordinate-order path
requires exactly the count bounded by the later-coordinate displacement.
This remains true if the new edge cancels an earlier opposite edge.
The full path-word telescoping therefore gives the fundamental bound
`epsilon ell(r+ell)`, and the adjoint comparison supplies the factor two.
No global periodic gauge chart is required.

The complete Dirac kernel contributes

\[
 8\varepsilon[rS_1(e^{-\sigma})+S_2(e^{-\sigma})].
\]

This is valid for both the column sum and the row sum restricted to
the support of the input vector. The output is unrestricted. The
`S_2` term retains paths that leave the localization patch. There is
no tail truncation or restriction of the flat inverse to a box.

For the actual multilevel forest, the recurrence
`e_(t+1) <= epsilon+3e_t` gives
`e_t <= (3^t-1)epsilon/2`. Each single history entry has at most eight
actual forest edges at each level. Its unfolded length is
`4(L-1)`, and a Gram pair has unfolded length `8(L-1)`. The coefficient
`L^(-4)` and all `L^4` cell entries are retained. Multiplication by
`2/(L-1)` gives the stated complete Gram error

\[
 \varepsilon[32r+256(L-1)+16]\le288r\varepsilon
 \qquad(r\ge L).
\]

The gauge transformations at the roots of all levels are the values of
one fine tree gauge, so the interlevel discrepancies remain covariant.
The history coisometry is estimated without replacing it by one built
solely from the fine field.

## 3. Localization of a nonnormal matrix

The discrete tent is normalized exactly by

\[
 \sum_n\phi_r(n)^2=\frac{2r^2+1}{3r},\qquad
 \frac{\sum_n|\phi_r(n+1)-\phi_r(n)|^2}{\sum_n\phi_r(n)^2}
 =\frac6{2r^2+1}.
\]

Its fourfold tensor product gives a true fine-coordinate partition
with `sum_z theta_z(x)^2=1`. It does not suppress any internal cell
mode. The full Dirac and Gram commutators are bounded, respectively,
by `4 sqrt(3) S_1/r` and `8 sqrt(3)/r` after the lift. Thus

\[
 K=\left\lceil2616(4S_1+8)\right\rceil,
 \qquad r=KL
 \quad\Longrightarrow\quad
 \left(\sum_z\|[\mathcal A,\theta_z]v\|^2\right)^{1/2}
 <\frac{\|v\|}{1308L}.
\]

The local comparison has another budget `1/(1308L)` under the stated
curvature threshold. Combining both losses with the **full** flat
singular lower bound gives the exact arithmetic

\[
 \frac1{327L}-\frac1{1308L}-\frac1{1308L}
 =\frac1{654L}.
\]

The argument estimates the norm of `A theta_z v` and uses the triangle
inequality in `ell^2(z)`. It does not assume normality or infer a lower
singular bound for a principal compression.

## 4. Every compatible volume, holonomy, and weighted history level

The moment bounds for `A` imply finite zeroth and first row/column
moments for `A^dagger A`. I checked the reindexing `z'=z-pN`,
`n=q-p` in the full winding sum. It proves

\[
 (\mathcal A^\dagger\mathcal A)_{\Omega,\epsilon}
 =\mathcal A_{\Omega,\epsilon}^\dagger
                 \mathcal A_{\Omega,\epsilon}.
\]

Applying the imported positive cover-quotient lemma to the square is
therefore valid. All thermal characters have modulus one, and the
finite quotient is square. This supplies invertibility at every
compatible volume, even when a localization patch is larger than that
volume. Arbitrary compact holonomies are not excluded.

The larger history domain keeps the fine curvature at
`epsilon_*/L^2` and the level-`s` discrepancy at
`epsilon_* 9^s/L^2`. The complete weighted sum is

\[
 \sum_{s=0}^{k-2}(3^{k-1-s}-1)9^s
 =\frac{(L-1)(L-3)}{24},
\]

so the Gram discrepancy costs exactly
`4 epsilon_* (L-3)/(3L^2)`. At `k=1` it is zero, correctly reflecting
that no earlier interlevel substitution enters `Q_history`.
The denominator with `+289` bounds the sum of this cost and the
local curvature cost by `1/(1308L)`. The original `654L` inverse
bound therefore remains valid on this enlarged domain. Its
physical-spacing interpretation is conditional and is not a
probability estimate on the interacting measure.

## 5. Complex perturbations, mass, and inverse decay

The complex argument retains the analytic inverse-path convention in
place of conjugating complex coordinates. The complete perturbation
majorant is

\[
 \|\Delta\mathcal A\|
 \le\rho[12S_1(e^{-\sigma/2})+96].
\]

For the Gram term, `16k` actual link occurrences yield
`kappa_L(exp(48k rho)-1)`, bounded by `96 rho` using
`2k <= 3^k-1`. No unfolded fine-word count is substituted for this
actual complex-coordinate count.

The two perturbations, complex links and additive current reference
mass, consume `1/(2616L)` each. Multiplication by `654L` gives exactly
one half, so the inverse bound is `1308L`. The spatial exponential
conjugation then costs
`vartheta[4S_1(e^(-sigma/2))+32]`; its separate half budget yields
`2616L exp(-vartheta dist(x,y))` for the full spinor/color block.
The torus distance difference is bounded by each cover displacement,
which preserves every winding in this estimate.

The mass is explicitly a current auxiliary reference mass. At later
blocking depth it is not the unknown microscopic critical mass. The
conditional Pfaffian is nonzero on the complex inverse domain, but
this says nothing about the unlifted physical Pfaffian or its sign.

## 6. Source scope and limits

The exact Gaussian source identity preserves its left-source sign,
the full quadratic contact, every original source degree, the
conditional Pfaffian and scalar normalization. From
`||F_i(a)|| <= sqrt(a) u_i` and `R=aL`, the two real-background
exponent coefficients are exactly `1962 h sqrt(R)` and `327 R`.
The signed-reference version gives `3924 h sqrt(R)` and `654 R`.
The complex forest norm `exp(24k rho) <= 4/3` gives `5232 h sqrt(R)`
and `654 R` in the complex version.

These source-factor bounds are in the stated global C10 projective
exterior norm, at fixed terminal radius `h`. They do not supply the
canonical coefficient/row contraction refuted in PR #87; they do not
bound a rooted sum of background Taylor coefficients by replacing it
with a polydisc supremum. At complex links the original source rows
must satisfy their assumed norm bound there; unitarity at the real
center alone does not imply it.

The source exponential alone is bounded. The conditional Pfaffian,
kernel normalization and remaining interactions remain separate exact
parts of the full identity. The result proves neither the weight of
complementary histories nor their source moments, signed physical
normalization, composite counterterms, next-input membership, or the
critical trajectory. It cannot complete the frozen C14/C15/B08
acceptance statements.

## 7. Independently executed finite replay

From the repository root I ran

```sh
python3 -I -B n1/research/intrinsic_covariance_20261125/verify_intrinsic_covariance.py
```

The replay passed with exact integers and rational arithmetic. It
reported 24 tent normalizations, 24 difference identities, 408 full
translation checks, 3,750 four-dimensional tensor checks, all 81 sites
and 972 spin/color coordinates of one cell, 6,561 ordered cell pairs,
5,000 oriented coordinate words, 64 complete interlevel counts, 64
weighted geometric sums, 82 moment-series coefficients, and 16 rational
constant budgets. These counts describe only the finite identities
executed. Depth, volume and group-size uniformity follow from the
written estimates reviewed above, not from extrapolating the replay.
