# Inverse heights and a common vacuum divisor for an adjacent pair

[Lean entry](SeaMoment/Result.lean) · [Fixed-period application](SeaMoment/Application.lean) · [Growing error](SeaMoment/Escape.lean) · [Build and audit](REPLAY.md)

A small increase of the original vacuum bounds an **inverse-square moment** of the height read by one adjacent pair, including at strictly zero sea mass. In the other direction, a fixed sign test on a fixed interior band witnesses an exponentially large change when both ordered numerators are divided by the massless vacuum and the comparison mass exceeds the vacuum scale. This second result applies to direct, uncompensated substitution.

## Statement

Use the same fixed four-antiperiodic regulator and ordered adjacent rows as in the [vacuum comparison](../overlap_d01_vacuum_comparison_20261231/README.md). Write $M=12n^4$ for the number of slots, $p_s$ for the oriented Pfaffian, $g$ for the gauge density and $Z_s=\int gp_s$ for the original vacuum. The normalized bare reading is $V_s(\phi)$, with a Borel test of the link $u$ and height $c$, of modulus at most one. The positive measure $\nu_s$ is the height reading of the transported row. Its total mass is at most $C_*=(\sqrt{13}-3)/4$. The edge law has density $|R_{ab}(u)|$ relative to probability Haar times $\nu_s$, hence half this height mass. Use whole height projections throughout.

For $0\le s<t\le1$ set

$$
w(c)=\max\left\{\frac17,\,1-\frac32 c^2\right\},\qquad
B_{st}=\frac{2}{M(t^2-s^2)}\left(\frac{Z_t}{Z_s}-1\right).
$$

The [moment theorem](SeaMoment/Moment.lean) gives

$$
\int \frac{w(c)}{c^2}\,d\nu_s\le B_{st},\qquad
\int\frac{d\nu_s}{c^2}\le B_{st}+\frac32\nu_s(\mathbb R).
\tag{1}
$$

Both integrands are integrable. The value at $c=0$ can be set to zero since $\nu_s$ is carried by $(0,1)$. For every Borel $E\subseteq\{|c|\le b\}$, $b\ge0$,

$$
\nu_s(E)\le\frac{b^2}{w(b)}B_{st},\qquad
\max_{\phi=0\ \mathrm{off}\ E}|V_0(\phi)|=\frac{\nu_0(E)}2 .
\tag{2}
$$

Here and below the test constraint concerns only the height component of the support. Tests may jointly use the link and the height. The [maximizer](SeaMoment/Extremal.lean) reads the sign $\sigma(u)$ of the adjoint matrix entry, positive at zero, and multiplies by the height indicator.

## Proof at finite cutoff

On the gauge support let $X=VA$ be the Wilson polar decomposition, $A=|H|$, and $D=(I+V)/2$. Let $E_c$ denote the full projection of $D^*D$ at $c^2$. Put $m_c=\operatorname{Tr}E_c$, $h_c=\operatorname{ReTr}(AE_c)$ and $k_s(c)=c^2+s^2(1-c^2)$.

1. **The compression.** The polar circle relation and cyclicity of the trace give $\operatorname{ReTr}(E_c X E_c)=(2c^2-1)h_c$. The four unitary hopping terms give $\|(X-3I)E_c\|_{\rm HS}^2\le16m_c$. Using $\|XE_c\|_{\rm HS}=\|AE_c\|_{\rm HS}$ and expanding $0\le\|(A-qI)E_c\|_{\rm HS}^2$ gives
   $$
   (2q+6-12c^2)h_c\le(q^2+7)m_c.
   $$
   Take $q=1,7$ to get $w(c)h_c\le m_c$. This uses the [projected trace](SeaMoment/Compression.lean) and the [two scalar tests](SeaMoment/Pencil.lean), without assuming $A$ commutes with $E_c$.
2. **The original determinant.** On each field $p_s^4=\prod_c k_s(c)^{m_c}$. Every interior $m_c$ is divisible by four by the [polynomial multiplicity computation](../overlap_d01_vacuum_comparison_20261231/SeaRatio/Quartet.lean). For $s>0$ set $F_c=(m_c/4)(1-c^2)/k_s(c)$ at $c>0$ and $F_0=0$. With $\Delta=t^2-s^2$, Bernoulli's inequality on each interior block gives
   $$
   p_s\left(1+\Delta\sum_c F_c\right)
   \le p_s\prod_c(1+\Delta F_c)\le p_t .
   $$
   [Grouping](SeaMoment/Grouping.lean), [one block](SeaMoment/Price.lean) and [all distinct factors](SeaMoment/Polynomial.lean) retain the true multiplicities. At height zero only monotonicity is used.
3. **The reading.** The actual response on the block is $r_s(c)=4c^2(1-c^2)h_c/k_s(c)$. Thus $w(c)r_s(c)\le16c^2 F_c$, including both endpoints. For $v\ge0$ with $v(c)c^2\le L w(c)$ this bounds $\Delta p_s\sum_c v(c)r_s(c)$ by $16L(p_t-p_s)$. The [gauge integral](SeaMoment/Field.lean) of $p_s\sum_c v(c)r_s(c)$ against $g$ is $8M Z_s\int v\,d\nu_s$ for bounded tests. This fixes the coefficient $2/M$.
4. **The endpoint.** First use [bounded Borel convergence of the original readings](SeaMoment/Endpoint.lean) as $s$ tends to zero along the interpolation grid. Then apply [monotone truncation](SeaMoment/Unbounded.lean) at the fixed regulator. This proves integrability as well as the bound for every such Borel $v$. In particular $c^{-2}\le w(c)c^{-2}+3/2$ on the support. No fieldwise division at a zero of $p_0$ enters the proof.

## An actual small window at the selected period

Fix the selected physical period $P=n a$ and the initial plateau data of [Interval (1)](../overlap_adjoint_20261205/overlap_window_interval_dec28.md). Here $N$ is the cutoff level. Apply [Positive §1 (1)](../overlap_adjoint_20261205/SharpResonance/positive.md) on the same trajectory with precisely its analytic hypotheses, limits, four seams and vacuum. Its input for this application is

$$
t=a^2 e^{-z},\qquad Z_t/Z_0-1\le K_N(e^{-2z}+v),\qquad
z=\sqrt{x_N},\qquad v=a^{1-10^{-9}},\qquad K_N=C(1+N)^C.
$$

The [finite implication](SeaMoment/Application.lean) holds for any supplied budget of this form. Substitution into (1) and (2) gives

$$
|V_0(\phi)|\le
\frac{b^2}{w(b)}\frac{K_N(1+v e^{2z})}{12P^4}
\le\frac{b^2 K_N}{3P^4}
\tag{3}
$$

for tests supported on $|c|\le b$. The last step assumes $b^2\le1/3$ and $v\le e^{-2z}$. Both hold eventually for $b=O(a)$ along the stated fixed plateau, because $a$ decreases geometrically and $x_N$ grows linearly. Thus the bound is $O((1+N)^C a^2)$ there, also covering every fixed compact interval of the [renormalized height](../overlap_adjoint_20261205/overlap_window_height_dec25.md). This use of the written source estimate is conditional. No uniformity in $P$, plateau or arbitrary external row is inferred.

## Keeping the same denominator

A different question is what happens to an uncompensated numerator if the divisor stays at $Z_0$. Put $Q=Z_t/Z_0$. For every Borel height set $E$ and $0<t\le1$ the [exact optimum](SeaMoment/Exact.lean) is

$$
\max_{\phi=0\ \mathrm{off}\ E}
|Q V_t(\phi)-V_0(\phi)|
=\frac{Q\nu_t(E)-\nu_0(E)}2
\le \frac{C_*}{2}(Q-1).
\tag{4}
$$

The excess $Q\nu_t-\nu_0$ is positive by the earlier ordered comparison. After multiplication by the common Haar density the sign is still $\sigma$. Thus $\sigma\mathbf1_E$ attains (4) simultaneously for all masses at fixed window. The upper bound also follows from the same comparison. For (4) the complex phases and the two raw readings occur inside one difference.

There is a compulsory [pressure increase](SeaMoment/Growth.lean). For $0\le s<t\le1$ write $r_n=1/4$ for $n\ge3$ and $r_2=4/25$. Then

$$
Z_t/Z_s\ge\exp\left(\frac{3r_n}{28}n^4(t^2-s^2)\right).
\tag{5}
$$

Indeed the [bulk estimate](../overlap_d01_spectral_response_20261231/SeaFilter/Distribution.lean) gives $M r_n\le\sum_c4c^2(1-c^2)h_c$. Since $h_c\le7m_c$, the sum of $m_c(1-c^2)$ is at least $M r_n/28$. On every height $k_s\le k_t\exp(-\Delta(1-c^2))$, since $0<k_t\le1$. Take products, fourth roots and integrate. This argument also covers a zero of the lower Pfaffian.

On the fixed band $E_*=\{1/400<c^2<399/400\}$ the positive-mass height measure has mass at least $71/6400$. Hence [one specified test](SeaMoment/Escape.lean) satisfies

$$
|Q V_t(\sigma\mathbf1_{E_*})-V_0(\sigma\mathbf1_{E_*})|
\ge\frac{71}{12800}\exp\left(\frac3{175}n^4t^2\right)-\frac{C_*}2 .
\tag{6}
$$

This tends to infinity whenever $n^4t^2\to\infty$. For example the [height scale (2)](../overlap_adjoint_20261205/overlap_window_height_dec25.md) $t=q_N\asymp a/(1+N)$ has this property at fixed period. The obstruction already occurs on the interior band. It does not assert divergence of a low-window contribution, of the difference with separate normalizers, or of a compensated or interpolated source. The [scope hold](../overlap_adjoint_20261205/SharpResonance/ROOT_SCOPE_HOLD.md) concerning independently controlled sharp comparison rows remains in force. No score change is requested.

## Provenance

Adjoint overlap [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Parent [adab9d803](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/adab9d803e240f5dc087faf21252ff26243a4995) in [#2169](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2169). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematics, formalization and verification.
