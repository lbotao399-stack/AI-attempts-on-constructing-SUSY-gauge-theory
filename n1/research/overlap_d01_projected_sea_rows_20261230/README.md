# Two projected rows on the original positive sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Original readings](SeaRows/Reading.lean) · [Window bounds](SeaRows/Window.lean) · [Verification](REPLAY.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for this Lean formalization and verification on 30 December 2026. The source base is [8e76a09aa](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8e76a09aafa779c5f47828d5d1c6a19b46b5b558). This construction supplement concerns the adjoint overlap D01.2 trajectory. It changes no regulator, milestone, score or physical input.

The starting point is the [finite residual stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean) on the [original ordered field word and product gauge law](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean). The target statements are the matrix and row estimates in [Source §§1–2](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) and the single-line part of [Sharp §§1–2](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md). All new names are in `XuGap.SeaRows`. Import `SeaRows.Window` for the entire package.

## What the original measurements bound

Fix an actual stage $s$ with $0<\rho$ and $m=a\rho\le 1$. Write $D$ for the massless overlap and $E_c$ for the full eigenspace projector of $D^*D$ at $c^2$, with $c\ge0$. The two continuous rows $f,g$ may both depend on the same gauge field $U$. Write $F_U(u,v)$ for `fieldWord U m 2 ![u,v]`, including the vacuum factor. Use the full product of link Haar measures $dU$, gauge density $G$, vacuum $p_m$ and the stage's own $Z_m$. Define

$$
 T(f,g)=\frac{1}{Z_m}\int G(U)
  \sum_{c}\left|F_U(fE_c(1-D),g)\right|\,dU,\qquad
 Q(g)=\frac{1}{Z_m}\int G(U)p_m(U)\|g\|^2\,dU .
$$

For a row with $\Gamma f^*=\sigma f^*$ and $\sigma^2=1$ throughout the active set, let $f'=\bar f J_{\rm spin}$. Use the actual ordered expectation

$$
 B(f)=-\sigma\,s.\mathrm{read}\big(2;(f(1-D),f')\big).
$$

[Reading](SeaRows/Reading.lean) proves that this complex reading is real and nonnegative and that

$$
 m\,T(f,g)^2\le B(f)\,Q(g),\qquad
 T(f,g)\le H\sqrt{B(f)/m}\quad\text{if }\|g\|\le H .
$$

The bound on $g$ need only hold where $G\ne0$. The first inequality keeps the full second moment. It permits dependence of the two rows through the gauge field. No independent draw is introduced. The absolute value and the sum over distinct heights both precede integration.

| Lean name | Role |
|---|---|
| `stage_positive`, `stage_real`, `stage_empty` | Prove $Z_m>0$, its reality and the empty reading at the original stage. |
| `signed_pair`, `read_price`, `budget_nonneg` | Recover $B(f)$ from the positive quadratic form with the ordered sign. |
| `density_ok`, `read_eq` | Establish integrability and identify the variation of the undivided projected words. |
| `original_second_moment`, `original_source_bound` | Give the two inequalities above. |
| `total_sq` | Give the moment inequality for arbitrary continuous rows using the real part of the centered diagonal. |
| `comparison_rows` | Cancel the physical $a$ against a supplied two-row counting bound at either setting of the unit mark. |

## Matrix identities and signs

On $G\ne0$ put $M=mI+(1-m)D$, $R=M^{-1}$ and $K=R(1-D)$. The [massive inverse](SeaRows/Sea.lean) exists by the native positive-mass theorem. It commutes with $D$. The [matrix identities](SeaRows/Square.lean) and [height equations](SeaRows/Heights.lean) give

$$
 R=I+(1-m)K,\quad K+K^*=2mKK^*,\quad d_c^2=m^2+(1-m^2)c^2,
$$
$$
 d_c^2 RR^*E_c=E_c,\qquad d_c^2 KK^*E_c=(1-c^2)E_c.
$$

The [kernel calculation](SeaRows/Kernel.lean) gives $R E_0=K E_0=E_0/m$ and $K E_1=0$. [Cutoff](SeaRows/Cutoff.lean) proves $0\le c\le d_c\le1$ and $d_c\ge m$ on the finite spectrum. The massive radius is strictly increasing on nonnegative heights for $m<1$. At $m=1$ the formulas still use the original projections.

The pairing convention is $L_A(f,g)=fAC^{-1}g^T$ with $C^{-1}=-C$. [Source](SeaRows/Source.lean) uses the existing [exterior contraction](../mass_gap_u02_occupied_20261228/ExteriorEquation.lean) to remove the last argument with the row $gR C^{-1}$. This gives $F_U(f,g)=p_m L_R(g,f)=-p_m L_R(f,g)$. The two-row left-source coefficient is $-F_U(f,g)$. Putting $1-D$ on the first row recovers the unscaled centered line exactly. In particular the sign in $B(f)$ is fixed by the field order. [Charge](SeaRows/Charge.lean) proves the common-height rule on the two ends and the vanishing of every mixed-height coefficient. No basis is selected in a repeated eigenspace.

By [chirality](SeaRows/Chirality.lean) and the [positive diagonal](SeaRows/Price.lean), $C^{-1}(f')^T=\sigma f^*$ and

$$
 \sigma L_K(f,f')=m\|K^*f^*\|^2 .
$$

The [variation estimate](SeaRows/Variation.lean) uses Parseval on both projected ends to give $\sum_c |L_{E_cK}(f,g)|\le\|K^*f^*\|\|g\|$. Integrating the resulting positive quadratic inequality on one sea gives the moment bound. [Average](SeaRows/Average.lean) uses a nonpositive discriminant, so zero second moments need no division. The orientation and normalization in [Law](SeaRows/Law.lean) use the original [positive Pfaffian orientation](../mass_gap_u02_original_denominator_20261228/ActualU2ChargeOrientation.lean).

## Coalescing heights

[Semicontinuous](SeaRows/Semicontinuous.lean) supplies a measurability argument for the variation at a moving finite spectrum. At a reference field, interpolate phases in the squared height variable. For a nonzero complex entry $z$ use $|z|/z$, and at zero use $1$. The resulting polynomial in the energy matrix has norm at most one there and [attains the full variation](SeaRows/Interpolate.lean). Freeze its scalar coefficients while varying the field. Its norm and its two-row evaluation are continuous at the reference point. At every nearby field the modulus of that evaluation is bounded by the moving norm times the moving variation. Every nonnegative strict lower bound therefore persists locally. This proves lower semicontinuity even when heights merge. At a zero of the gauge weight, nonnegativity suffices for the weighted assertion. [Integrable](SeaRows/Integrable.lean) dominates this Borel density by continuous row norms times the original vacuum density on the compact configuration space.

## Marking and physical units

[Contact](SeaRows/Contact.lean) treats the two values $\iota=0,1$ in

$$
 M_c=(1-m)L_{E_c K}(f,g)+\iota L_{E_c}(f,g).
$$

With $\iota=1$ this is exactly $L_{E_c R}(f,g)$. The difference of the two choices has total variation at most $\|f\|\|g\|$. For either choice and arbitrary complex weights with $|w_c|\le H\min(1,d_c/(ab))$, [Window](SeaRows/Window.lean) gives

$$
 \sum_c|w_c M_c|\le\frac{H}{ab}\|f\|\|g\|
 \le \frac{H C_0}{b}\qquad\text{if }\|f\|\|g\|\le a C_0.
$$

The bound also holds with $c$ in the weight condition. The unweighted bound is $\|f\|\|g\|/m$. The unit term is included exactly once. Neither estimate has a rank factor.

## Scope

The row and integral results are finite-cutoff theorems on the positive sea. The analytic estimates for the actual transported rows in [Columns](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md) and [Paths](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md), extra retained random variables, multi-line matching estimates and the choice of a uniform limiting trajectory are separate tasks. In particular this package supplies no uniform positive lower bound for $Z_m$ as the cutoff changes. It makes no claim at exactly zero sea mass, about all of U1 or about the existence of a continuum theory.
