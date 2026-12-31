# The single level in Vacuum energy (21)

Read [Vacuum energy (19)–(21)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L530-L616) together with
[Physical charges (6), (9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md#L145-L199) and
[Short distance (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_short_distance_dec25.md#L67-L130).
The source of the existing scalar selection is
[U05 adaptive normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/SOURCE.md#L38-L42).
The point here is to **derive** the admissible-error test, the charge
lower bound and its exponent from more elementary readings, before
applying that selection.

## 1. Specify the readings before estimating them

Fix the cell, a common functional and a level $q>s$.
Let $r=a_q$ be the mesh here, $S_*=\widehat S_q$, $h>0$ and
$J=\Lambda(\sigma S+\tau T)$ in the level-$q$ fields, with
$\Lambda>0$, $|\sigma|^2+|\tau|^2=1$. All readings below are complex.
Take the profiles of [free.md](free.md), translated and scaled by $r$.
The notation $O(\partial f)$ below uses the **scaled derivative template**
$(\partial f)^{(q)}$. The physical derivative of $f^{(q)}$ has a further
factor $1/r$.

* $v_S,v_T$ test $\sum_\mu S_{\mu,1}(\partial_\mu g)$ or
  $\sum_\mu T_{\mu,1}(\partial_\mu g)$ against $\bar T_{4,\dot2}(g')$.
* $v_Z=-\sum_\nu t^\nu_{12}\omega(B_1(\partial_\nu g)B_2(g'))$.
* For $I,J'\in\{S,T\}$, $v_{IJ'}$ is the ordered reading of
  $(\bar I_{\nu,\dot2}(\partial_\nu f_1)-\bar I_{\nu,\dot2}(\partial_\nu f_2))
  J'_{\mu,1}(\partial_\mu f)B_1(g)B_2(g')$, summed over both axes.

All labels in these readings are normalized at $q$. For the interacting
functional we need the [two equations](ChargeCalibration/Normalization.lean)
$$
 \frac{\Lambda}{r}(\sigma v_S+\tau v_T)=0,\qquad
 \left(\frac{\Lambda}{r}\right)^2 F(v)=\frac{a}{r}v_Z,
 \qquad
 F(v)=\bar\sigma\sigma v_{SS}+\bar\sigma\tau v_{ST}
      +\bar\tau\sigma v_{TS}+\bar\tau\tau v_{TT}.
$$
The first current in the nested reading is the reflected one.
The conjugate on its coefficients is essential. The hypotheses include
conservation and a *scalar* action on the two bilinears, with one real
$a$ throughout the chain. The [action note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_supercharge_action_dec25.md#L500-L548)
explains the change of bilinear basis. A scalar action is preserved by
that basis change. We do not infer scalarity from a single reading.
Supplying these equations in all the small-cell histories remains open.

The counts $(n_F,n_\lambda)$ are $(2,2)$, $(0,4)$, $(2,6)$, respectively.
Multiply the rows by $u=S_*^2h^2,h^4,S_*^2h^6$ and call the result $y$.
Then $\sigma y_S+\tau y_T=0$ and $a y_Z=G F(y)$ with
$$
 G=\frac{\Lambda^2}{r S_*^2 h^2},\qquad s_q=G|\sigma|^2 .
$$
In particular only one inverse mesh remains. These cancellations are
[`normalized_conservation` and `scaled_flux`](ChargeCalibration/Normalization.lean).

## 2. Stability with no phase selection

Use free entries $0,T_0,Z_0,c_0Z_0,M_{ST},M_{TS},M_{TT}$ from
[the two tests](free.md), or any such table with $T_0 Z_0\ne0$, $c_0>0$.
Write $D_0=c_0Z_0$ and set
$$
 A=1+|T_0|^{-1}+|Z_0|^{-1}+|D_0|^{-1},\quad
 B=1+\sum_{IJ'\ne SS}|M_{IJ'}/D_0|,\quad \theta=(64BA)^{-1}.
$$
Suppose **each** of the seven absolute errors of $y$ is at most
$d\le\theta$. Divide the first two readings by $T_0$, the derivative
by $Z_0$ and all four fluxes by $D_0$. In these variables $z$ the
first four entries differ from $0,1,1,1$ by at most $\delta=Ad$ and
the mixed entries have norm at most $B$ since $\delta\le1$.
Conservation is unchanged and $a z_Z=c_0G F(z)$.

Since $|z_T|\ge1/2$, conservation gives $|\tau|\le2\delta|\sigma|$.
Thus $|\sigma|^2\ge1/2$ and $|\sigma|\ge1/2$. Retain both mixed terms.
The [four-term estimate](ChargeCalibration/Flux.lean) gives
$$
 |F(z)-|\sigma|^2 z_Z|
 \le (2+4B+4\delta B)\delta|\sigma|^2
 \le 10B\delta|\sigma|^2 .
$$
Since $|z_Z|\ge1/2$, division gives
$$
 |a-c_0s_q|\le20 B A d\,c_0s_q,\qquad
 \tfrac12c_0s_q\le a\le\tfrac32c_0s_q,\qquad a\ge c_0G/4 .
$$
Here $20/64<1/2$. Only free amplitudes with proved or specified
nonvanishing and entries with an explicit floor have been divided out.
See [`action_error` and `calibrate`](ChargeCalibration/Calibration.lean).
The [physical specialization](ChargeCalibration/FreeInput.lean)
has $c_0=16$, so in particular $a\ge4G$.

## 3. An ordered column bound

In [the composite lift (11)–(12)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_composite_step_dec25.md#L387-L400)
and [the inverse convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_division_inverse_dec24.md#L169-L216),
a step for a current column has the factor $L^{-4}M_q^{-1}$.
The factor $a_q^4$ in stencil units matters. Put $B_q=L^{7/2}M_q$
on the two-dimensional current space and $w_q=\Lambda_q(\sigma_q,\tau_q)$.
Read this step backwards. The exact hypotheses of
[`Chain`](ChargeCalibration/Transport.lean) are $L>1$, $\nu>0$,
$J\in\mathbb N$, $U\ge1$, $I,K>0$ and
$$
 r_q=Lr_{q+1},\quad w_q=\sqrt L B_qw_{q+1},\quad I\le\Lambda_0^2/r_0,
 \quad S_{*,q}^2h_q^2\le K(L^\nu)^q ,
$$
$$
 \|B_q\|^2\le U\ (q<J),\qquad
 \|B_q-1\|\le\sqrt{L^\nu}-1\ (q\ge J).
$$
Here 1 in the norm is the identity and the metric is the Euclidean
operator norm on the coefficient plane. The late bound follows if one
supplies the uniform convergence in
[Charged powers (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_charged_powers_dec25.md#L154-L185)
in this fixed basis. Convergence and the early and field bounds must hold
over the histories in question. No estimate for a product of inverses is
needed in this direction.

By the unit-vector condition $X_q=\|w_q\|^2/r_q=\Lambda_q^2/r_q$.
Then $X_q\le\|B_q\|^2 X_{q+1}$ and induction gives
$I\le U^{\min(q,J)}(L^\nu)^q X_q$. The field bound costs a second
$(L^\nu)^q$. With $R=L^2$, whenever the comparisons apply,
$$
 a\ge c/(R^q)^\nu,\qquad c=c_0 I/(4U^J K)>0 .
$$
This is [`calibrated_lower`](ChargeCalibration/Gain.lean).

## 4. Paying for the comparisons once

For each of the seven rows expand in finitely many words with coefficients
$b_j$. Let $x_j$ be the observed reading, $p_j$ the signed partition sum
of (20) and $z_j$ the corresponding Wick value. The same $p_j$ must occur
in both bounds. The [per-word hypotheses](ChargeCalibration/Comparison.lean)
are
$$
 |x_j-p_j|\le D_j W/L^{14q/5},\qquad |u p_j-z_j|\le e_j,\qquad
 |u|\sum_j |b_j|D_j\le C_0 L^{4q/5},\quad
 \sum_j|b_j|e_j\le\epsilon(q).
$$
The finite sums with $x_j,z_j$ are the prescribed raw and free readings.
These requirements include the amplification by the field normalization
and the finite profile norms. They follow, for example, if the stated
word bounds are supplied and the normalized price is subexponential
uniformly as in the growth scale of [Short distance (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_short_distance_dec25.md#L77-L89).
By the triangle inequality and $14/5-4/5=2$ the common absolute error
can be taken to be $\epsilon(q)+C_0W/R^q$.
The mass test is separate. Fix $z\ne0$ and
$m z=\sum_j b_j x_j$, $|x_j|\le D_jW$, $\sum_j|b_j|D_j\le C$.
One can read the [plateau pair](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L585-L589) with
$z=t^4_{12}\int g\ne0$. Then $|m|\le CW/|z|$ by
[`mass_bound`](ChargeCalibration/Panel.lean).

Fix the cell constants, $\epsilon(q)\to0$ and $s$ before the box.
Take $q_0>s$ with $\epsilon(q)\le\theta/2$ for **all** $q\ge q_0$.
For any $W\ge1$ set $T=2C_0/\theta$ and $P=R^{q_0}+RT$.
The [existing selection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveLevel851.lean)
gives $q\ge q_0$, $TW\le R^q\le PW$, also if $T=0$.
This pays the whole error. [`finite_scale`](ChargeCalibration/FiniteScale.lean)
selects $q$ **before** quantifying over experiments with this weight.
Each such experiment has $a>0$ and $|-m/a|\le(C/(|z|c))P^\nu W^{\nu+1}$,
where the denominator is $|z|\,c$. With
$W=\exp((H_{\rm note}+M+1)A_{\rm cell})$, the last step reuses
[`originalU05AdaptiveCalibration851`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcfd5ecebb8be62e4e0338986f94481a060ea11c/n1/research/mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05AdaptiveCalibration851.lean)
in [`cell_bound`](ChargeCalibration/Adaptive.lean).
The [energy argument](energy.md) handles the change of deficit, the
choice of cell and the identification of the same $a,m$.
