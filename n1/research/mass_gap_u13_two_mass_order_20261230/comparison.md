# Finite comparison on the original positive measure

Throughout $0<v\le 1/2$, $|h|\le 1/2$. Put $v_\pm=v(1\pm h)$. The sign on $h$ can exchange the two endpoints. No regularity in the bare coupling or fitting parameters will be used.

## 1. One central trace on both fields

Let $d_w$ be the actual unnormalized density `density β (Real.sqrt w)` against the original product link probability $\mu$. Abbreviate $d_0=d_v$ and $d_\pm=d_{v_\pm}$, so the subscript 0 here means the **center** at positive mass. Write $Z_j=\int d_j\,d\mu$ and $\pi_j=d_j\,d\mu/Z_j$. The [normalization](WardMassOrderTotals.lean) uses the original positive total and [product](WardMassOrderProduct.lean) identifies the compared law with $\pi_-\otimes\pi_+$. Positivity uses the specified even geometry. The weights are continuous on the full compact link space. All three vanish when the gauge factor vanishes.

On that factor's nonzero set, let $a_i$ be the ordered squared singular heights of the massless Majorana matrix. Multiplication by the unitary charge and permutation to the specified slots preserve the overlap heights. We have $0\le a_i\le1$. Set
$$
 b_w(a)=a+w(1-a),\qquad
 y_i=\frac{v(1-a_i)}{b_v(a_i)},\qquad
 T=\sum_i y_i^2,\qquad Y=\frac h4\sum_i y_i .
$$
Thus $0\le y_i\le1$ and every zero contributes one to $T$. By the [bottom multiplicity bound](WardMassOrderIndex.lean), $T\ge|\nu|$. The read $Y$ is $h$ times the [native force](../mass_gap_u04_positive_resolvent_20261230/WardResolventNative.lean) at reference mass zero and radius $\sqrt{v/(1-v)}$. In particular a single continuous function is available on the whole field space. The formula for the heights is used only where it holds.

The physical fourth power is the fourth power of the common gauge factor times $\prod_i b_w(a_i)$, by [Height](WardMassOrderHeight.lean). This accounts for the Majorana square and the squared singular values. Since $b_{v_\pm}(a_i)=b_v(a_i)(1\pm h y_i)$, [Trace](WardMassOrderTrace.lean) gives
$$
 d_\pm^4=d_0^4\prod_i(1\pm h y_i).
$$
The divided expression for $y_i$ has denominator at least $v>0$. The density identities require no division by a Pfaffian.

## 2. An exponential comparison with a strict remainder

Use $F_\pm=d_\pm e^{\mp Y}$ and $H=\sqrt{d_-d_+}$. Then for either sign
$$
 F_\pm\le d_0 e^{-h^2 T/32}
 \le d_0 e^{-h^2|\nu|/32},\qquad
 F_\pm^8\le d_0^7 H.                                               \tag{1}
$$
Indeed $1+x\le e^{x-x^2/8}$ for $|x|\le1$, and $e^{-2x^2}\le1-x^2$ for $x^2\le1/2$. The [scalar proof](WardMassOrderSlot.lean) works directly with the exponential. Apply the first inequality to $\pm h y_i$, multiply and take fourth roots. For the second part observe
$$
 H^8=d_0^8\prod_i(1-h^2 y_i^2)\ge d_0^8 e^{-2h^2 T}.
$$
This gives $H\ge d_0 e^{-h^2 T/4}$ and proves (1), including on the zero-gauge set by vanishing. See [Adjusted](WardMassOrderAdjusted.lean) and [Affinity](WardMassOrderAffinity.lean).

Set
$$
 C=\frac{Z_0^2}{Z_-Z_+}>0,\quad A=\frac{\int H\,d\mu}{\sqrt{Z_-Z_+}},\quad
 I_\pm=\int F_\pm\,d\mu,\quad D=\mathbb E_{\pi_0}e^{-h^2|\nu|/32}.
$$
Integration of (1) gives $I_\pm\le Z_0 D$ and $I_\pm^8\le Z_0^7\int H\,d\mu$. For the latter, apply the scalar inequality $8t^7 F_\pm\le7t^8 d_0+H$ at $t=I_\pm/Z_0$ and integrate. This uses the same $t$ on the whole original measure, by [Young](WardMassOrderYoung.lean) and [Holder](WardMassOrderHolder.lean). Consequently for independent $U,V$ at the two endpoints,
$$
 R_*=\mathbb E e^{Y(U)-Y(V)}=\frac{I_- I_+}{Z_-Z_+}
 \le C D^2,\qquad R_*^8\le C^7 A^2.                                \tag{2}
$$

## 3. An order statistic

Write $P_c=\Pr(Y(U)+c\ge Y(V))$. Then
$$
 \frac{A^4}{4}\le P_c\quad (c\ge0),\qquad
 P_c\le e^c R_*\quad(c\in\mathbb R).                                \tag{3}
$$
The upper bound follows by comparison with the exponential. For the lower bound, take $p=d_-/Z_-$, $q=d_+/Z_+$, $s=\sqrt{pq}$. The event $E$ and its image under swapping the two arguments cover the square when $c\ge0$, including ties. By symmetry,
$\int_E s(U)s(V)\,d\mu^2\ge A^2/2$. By Cauchy–Schwarz its square is at most $P_c\int_E q(U)p(V)\,d\mu^2\le P_c$. The [Lean proof](WardMassOrderLower.lean) implements this by a [pointwise square](WardMassOrderPair.lean), [swapping](WardMassOrderSwap.lean) and [optimizing a scalar](WardMassOrderFubini.lean). This lower bound works for any measurable common reading.

In particular, [Equivalence](WardMassOrderEquivalence.lean) yields
$$
 P_c^{16}\le 4e^{16c} C^{14} P_0.                                   \tag{4}
$$
A lower bound with any bounded positive slack suffices also for zero slack, with a potentially severe loss in the constant. This does not remove a slack diverging with the cutoff.

## 4. One endpoint with a bounded score

Define $K_\pm(X)=(Z_\pm/Z_0)e^{\mp Y(X)}$ and
$B_\pm=\mathbb E_{\pi_\pm}\min(1,K_\pm)$. Unlike the comparison in (3), this version requires the appropriate partition ratio or a bound for it. Exact [one-field](WardMassOrderOne.lean) and [converse](WardMassOrderLowerClip.lean) inequalities are
$$
 P_c\le(1+e^c C)B_\pm,\qquad B_\pm\le D,\qquad
 C B_\pm^{16}\le A^2,\qquad C^2 B_\pm^{32}\le4P_0.                    \tag{5}
$$
For instance on $E$, $K_-(U)e^c C K_+(V)\ge1$. For $a,b\ge0$ with $ab\ge1$, $\min(1,a)(1+b)\ge1$. Integrate this [cover](WardMassOrderCover.lean) using independence and $\mathbb E_{\pi_+}K_+=I_+/Z_0\le D\le1$. Exchange roles for the other endpoint. The remaining estimates follow from $B_\pm\le I_\pm/Z_0$, (1) and (3).

## 5. Consequences and limits

If $C$ stays in a fixed compact subinterval of $(0,\infty)$, (2)–(5) prove equivalence of uniform positive lower bounds on $A,R_*,P_0,P_c$ for any fixed $c\ge0$, and either $B_\pm$. For fixed $h\ne0$, (1) and $1-x\le e^{-x}$ give
$$
 \sqrt C\,\mathbb E_{\pi_0} e^{-h^2 T/4}
 \le A\le\sqrt C\,\mathbb E_{\pi_0} e^{-h^2 T/8}.
$$
Hence each such bound is also equivalent to $\pi_0(T\le K)\ge p$ for **some** constants $K<\infty,p>0$ independent of the late cutoff. For necessity split the upper expectation according to $T\le K$ and pay at most $e^{-h^2K/8}$ on the other side. Sufficiency follows from the lower estimate. This last interpretation is a paper corollary, also following from the [probe calculation](../mass_gap_u13_axial_imbalance_20261230/applications.md). It concerns all low modes. See [diagnostics](diagnostics.md) for why information on the net index alone need not imply it.
