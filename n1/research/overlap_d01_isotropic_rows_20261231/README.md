# Microscopic isotropy and a field-dependent row at zero sea mass

[Finite theorem](SeaIsotropy/LocalRows.lean) · [Supremum](SeaIsotropy/Maximum.lean) · [Limit](SeaIsotropy/Result.lean) · [Why rank matters](SELECTION.md) · [Verification](REPLAY.md)

The [coordinate comparison](../overlap_d01_all_record_pairs_20261231/README.md) fixes both labels before integration. Here **one arbitrary deterministic unit row suffices**. The second unit row may be selected after inspecting all the links. If the first row is also chosen after observation but is supported on a prescribed set of $d$ slots, the upper bound costs a factor $\sqrt d$. Both masses can range over the entire inner interval including zero.

## Finite statement on the original regulator

Use the untwisted four-antiperiodic regulator of side $n$ with $12n^4$ slots, gauge density $g$ and product Haar links $dU$. Write $D$ for the half-overlap, $K_x=(xI+(1-x)D)^{-1}(I-D)$ and $p_x$ for the vacuum Pfaffian in its original orientation. Set $Z_x=\int g p_x\,dU$. For a height $c$, let $E_c$ be the complete projection for eigenvalue $c^2$ of $D^*D$. A row $f$ has dual column $v_f=\bar f$. With the second insertion the charge partner of $k$, the native ordered coefficient on the support of $g$ for $x>0$ is

$$
A_x(f,k;c)=-g p_x\langle E_c v_f,K_x E_c v_k\rangle .
$$

At zero use the [undivided polynomial](SeaIsotropy/Original.lean) of the same ordered fields, including configurations on which $p_0=0$. Write $T_x(f,k;q)=Z_0^{-1}\int\sum_c q(U,c) A_x(f,k;c)\,dU$. The [identifications](SeaIsotropy/Reading.lean) recover the original bare value at zero and $Z_x/Z_0$ times the tuned value at positive mass. We use one divisor throughout.

Assume $0<y\le1$ and $Z_y\le(1+e)Z_0$. For **any** $x,z\in[0,y/2]$, Borel $q$ bounded by one, and Borel $k(U)$ in the unit ball,

$$
|T_z(f,k;q)-T_x(f,k;q)|\le \frac{Le}{\sqrt6\,n^2 y}. \tag{1}
$$

For any fixed $f$ of norm at most one take $L=1$. For a Borel unit-ball row $f(U)$ supported on a prescribed finite set $I$ take $L=\sqrt{|I|}$ when $I$ is nonempty. Empty support gives a zero reading. In particular an arbitrary unit color direction at a fixed site and spin costs at most $\sqrt3$. A row using all spin and color slots there costs at most $\sqrt{12}$. No distance or dependence restriction is imposed on $k$. For two fixed coordinates the [full variation](SeaIsotropy/Coordinate.lean) satisfies (1) directly, without passing through two separate comparisons to the middle mass.

## A stronger order of quantifiers

Prescribe any finite family $F_i$ with $\sum_i\|F_i\|^2\le L^2$, $L>0$. No orthogonality is required. For each field one may now choose, separately at each height,

* $x_c,z_c\in[0,y/2]$ in either order,
* $f_c=\sum_i a_i(c) F_i$ with $\sum_i|a_i(c)|^2\le1$,
* any $k_c$ with the single joint constraint $\sum_c\|E_c v_{k_c}\|^2\le1$.

The unit ball of a single row $k(U)$ qualifies by Parseval. The [majorant theorem](SeaIsotropy/Maximum.lean) gives one nonnegative integrable $W$ independent of all these choices with

$$
\sup \sum_c |A_{z_c}(f_c,k_c;c)-A_{x_c}(f_c,k_c;c)|
\le W(U),\qquad
\frac{\int W\,dU}{Z_0}\le\frac{Le}{\sqrt6\,n^2 y}. \tag{2}
$$

All projections in the two terms refer to the same field. The [selection theorem](SeaIsotropy/Majorant.lean) applies even if only the final quantity dominated by this supremum is measurable. It also records the nonnegative integral inequality. This formulation avoids any assumption of a measurable optimizer. The mass selections inside (2) are an envelope for testing, with physical single-mass readings identified by (1).

## Proof

**First row.** For $t\in(0,1]$ let $B_t(f)=\int gp_t\|K_t^*v_f\|^2\,dU$. The averaged Hermitian part of the weighted pairing is scalar on **all** deterministic rows. Indeed, the [independent color flips](../overlap_d01_root_orthogonality_20261230/SeaRoots/Cross.lean) kill distinct site-color labels after integration. Within one label opposite Weyl signs cancel by $K_t^*=\Gamma K_t\Gamma$. For two distinct slots with the same Weyl sign the charge column has just its partner entry, and the diagonal of the alternating form $K_t(-C)$ is zero. This kills the cross entry before integration. All diagonal prices are identical by the [coordinate symmetries](../overlap_d01_sea_translations_20261231/SeaTranslations/Paths.lean). Expanding the two rows now gives the [scalar form](SeaIsotropy/Scalar.lean) and the [exact calibration](SeaIsotropy/Calibration.lean)

$$
B_t(f)=\|f\|^2 B_t(e_j),\qquad
B_t(e_j)\le\frac{Z_y-Z_t}{6 n^4 t(y-t)}\qquad(0<t<y).
\tag{3}
$$

The inequality is the [single-coordinate budget](../overlap_d01_all_record_pairs_20261231/SeaLocal/Prices.lean). Equality in the first formula is asserted for the integrated energy.

**Mass difference.** Put $h_s(c)=c^2+s^2(1-c^2)$ and $w_s^2=(1-c^2)/h_s(c)$. Suppress the height and the common field. Work first on the positive gauge support with $0<x\le z\le t$. Set $a=p_x,\ b=p_z,\ P=p_t,\ \Delta=b-a,\ \lambda=(z-x)a$. The exact identity

$$
bK_z-aK_x=K_z(\Delta I-\lambda K_x)
$$

is [used before taking norms](SeaIsotropy/Factor.lean). On this height $K_x^* K_x=w_x^2 I$ and $\operatorname{Re} K_x=x w_x^2 I$ in the operator sense. The squared norm multiplier of the parenthesis is [exactly](SeaIsotropy/Offset.lean)

$$
S=\Delta^2+(\lambda^2-2x\lambda\Delta)w_x^2.
$$

At $0<c<1$ remove one full quartet from the product of the fourth powers of the Pfaffians. The [one-height inequality](SeaIsotropy/Deficit.lean) $a h_z\le b h_x$ gives $a(z-x)^2w_x^2\le\Delta$, hence $S\le b\Delta$. Repeating the removal between $z$ and $t$ gives $b w_z^2\le P w_t^2$. At $c=1$ both speeds vanish. At $c=0$ the available comparison is $a/x\le b/z\le P/t$. Here the **negative cross term** gives the [kernel identity](SeaIsotropy/Kernel.lean)

$$
S w_z^2=(b/z-a/x)^2\le (P-a)^2/t^2\le P(P-a)w_t^2 .
$$

Thus the same estimate $S w_z^2\le P(P-a)w_t^2$ holds everywhere. It does not require a quartet at zero. Since $a\ge p_0$, the [chord inequality](SeaIsotropy/Closed.lean), including $x=0$ by polynomial continuity, reads

$$
|A_z-A_x|^2
\le \big[g(p_t-p_0)\|E_cv_k\|^2\big]\,
     \big[gp_t\|K_t^* E_c v_f\|^2\big]. \tag{4}
$$

This is symmetric in the two selected masses after ordering them. No division by a vanishing vacuum at zero occurs.

**Summation and optimization.** Let $H(U)=gp_t\sum_i\|K_t^*v_{F_i}\|^2$. Cauchy in the frame coefficients at each height and Parseval give the [common energy bound](SeaIsotropy/Frame.lean) $\sum_c gp_t\|K_t^* E_c v_{f_c}\|^2\le H(U)$. By (3) its integral is at most $L^2(Z_y-Z_t)/D_t$ with $D_t=6n^4t(y-t)$. For $R>0$ use $2\sqrt{AB}\le A/R+RB$ in (4), then sum. The [single majorant](SeaIsotropy/Adaptive.lean) is

$$
W(U)=\frac{g(p_t-p_0)}{2R}+\frac R2 H(U).
$$

Taking $R=\sqrt{D_t}/L$ joins the increments $Z_t-Z_0$ and $Z_y-Z_t$ at the same price. At $t=y/2$ this proves (2). Use the singleton family or the coordinate window to obtain (1).

## Scope and the schedule

At the [published probe](../overlap_adjoint_20261205/SharpResonance/positive.md) $y=a_N^2 e^{-\tau}$ with $\tau=\sqrt{x_N}$, $P_{\rm phys}=na_N$ fixed, the input $e=K_N(e^{-2\tau}+w_N)$ with $0\le K_N$, $w_N\le e^{-2\tau}$ gives a bound $\sqrt{2/3}\,LK_N e^{-\tau}/P_{\rm phys}^2$. The [Lean limit theorem](SeaIsotropy/Result.lean) uses the relaxed constant one and gives simultaneous rapid decay in $\tau$ for polynomial $K_N$ and $L$, uniformly over all prescribed frames satisfying the budget. The schedule and the interacting estimate on $Z_y$ remain inputs.

The loss for unrestricted selection of **both** rows can reach volume order in the squared budget. The next physical question is whether the actual propagated left rows admit a small frame or a direct integrated energy bound in [the same units](SeaIsotropy/Increments.lean). Nothing here transfers the estimate to the larger probe $q_N$, includes arbitrary extra exterior slots, proves the interacting vacuum input or removes the [source comparison hold](../overlap_adjoint_20261205/SharpResonance/ROOT_SCOPE_HOLD.md).

## Provenance

Adjoint overlap [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Input [950a8aeab](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/950a8aeabe867f4f947d908073ed03d5ea599772) on [#2169](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2169). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematics, formalization and verification. No score change is requested.
