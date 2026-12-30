# Proof of the partition estimates

[Statement](README.md) · [Source of the chiral budget](SOURCES.md)

## 1. A monotone majorant for a moving matrix

Work first at one admissible link field and at positive masses $0<x\le y\le t\le1$. Suppress the common gauge weight $g$ for this calculation. Set $s^2=1-c^2$, $h_x=c^2+x^2s^2$, $\omega_x=s/\sqrt{h_x}$. For $c>0$ in the singular spectrum put $q_x=p_x/h_x$. One whole nonreal quaternion block gives a removable factor $h_x$ by the [positive mass product](../mass_gap_d01_vanishing_sea_mass_20261229/source.md). At $c=1$ the factor is one. Thus $q_x$ is nonnegative and nondecreasing. The [affine identity](SeaChiral/Affine.lean) is
$$
 h_x E_cK_x = E_c\big((1-D)D^*+x(1-D)(1-D)^*\big),
 \qquad h_y E_cK_y-h_xE_cK_x=(y-x)s^2 E_c .
$$
The norm of the cleared matrix is $s\sqrt{h_x}$, at most $h_t\omega_t$. Split the change in $p_x E_cK_x$ into the increment of $q$ multiplying the later cleared matrix and the change of the cleared matrix multiplying $q_x$. The latter term costs at most $(y-x)p_t\omega_t^2$ because $q_x\le q_t$. Consequently each increment in the atom costs at most
$$
 (R(y)-R(x))\,\|f_c E_c\|\,\|k_c E_c\|,\qquad
 R(x)= q_x h_t\omega_t+x p_t\omega_t^2 .
$$
See [the two terms](SeaChiral/Increment.lean) and [their individual bounds](SeaChiral/Rise.lean). The second term is needed even when there is just one moving block.

For $c=0$ the atom instead contains $p_x/x$ times a fixed form. Use $R(x)=p_x/x$, nondecreasing by removal of one kernel line. This calculation requires only one power of mass. For both choices
$$
 R(t)-R(x)\le (p_t-p_x)\omega_t+(t-x)p_t\omega_t^2,\qquad
 (t-x)^2 p_t\omega_t^2\le p_t-p_x .
$$
Indeed $(q_t-q_x)h_t\le p_t-p_x$, and $p_t-p_x\ge q_t(h_t-h_x)$ for an interior block. In the kernel use $p_x\le (x/t)p_t$. See [Span](SeaChiral/Span.lean) and [Slack](SeaChiral/Slack.lean).

Summing first and squaring second removes all dependence on the number of steps. With $d_x=g p_x$, $V_c$ the raw polygonal length at height $c$, and $m\in[0,t]$, this proves
$$
 \begin{aligned}
 |A_c(m)|^2
 &\le d_t\|k_c E_c\|^2\, d_t\|f_c E_cK_t\|^2,\\
 V_c^2
 &\le 4(d_t-d_0)\|k_c E_c\|^2\, d_t\|f_c E_cK_t\|^2 .              \tag{3}
 \end{aligned}
$$
The first bound uses just $q_m h_m\omega_m\le q_t h_t\omega_t$ or monotonicity of $p_m/m$. The estimates extend to $g=0$ by multiplication. To include zero nodes, replace **every** mass in a fixed finite list by its maximum with a common positive floor below $t$. Pass to the limit in the undivided polynomial on this field. This argument uses no convergence theorem under a varying gauge law. See [Point](SeaChiral/Point.lean), [Partition](SeaChiral/Partition.lean) and [Closed](SeaChiral/Closed.lean).

## 2. Same history, two choices of vacuum

Let
$$
 H_c=d_t\sum_i\|f_iE_cK_t\|^2,\quad
 H=\sum_c H_c=d_t\sum_i\|f_iK_t\|^2,\quad
 B(d,k)=\frac{d\,aD_*}{2k}+\frac{kH}{2}\quad(k>0).
$$
By Cauchy on the coefficient vector at each $c$, the second factor of each bound in (3) is at most $H_c$. Young's inequality before summing gives
$$
 \sum_c |A_c(m_c)|\le B(d_t,k),\qquad V\le 2B(d_t-d_0,k').
$$
Both hold even when the right row depends on the recorded family. Take $k=a$ and $k'=a\eta$. The separate per-height bounds for the size apply simultaneously to all nodes. Since $Z_0/Z_m$ decreases from one, summation by parts [at each height](SeaChiral/Normal.lean) gives
$$
 \widehat V\le V+(1-Z_0/Z_t)B(d_t,a).
$$
Thus [a common majorant](SeaChiral/Uniform.lean) for either length has integral at most
$$
 (D_*/\eta+D_*/2+S)(Z_t-Z_0)+2\eta S Z_t .                           \tag{4}
$$
Here $\int H\le2S Z_t/a$ and $\int d_x=Z_x$ on the very same history space. All the terms in the majorant are integrable by [Bills](SeaChiral/Bills.lean) and [Joint](SeaChiral/Joint.lean). Divide by $Z_0$ and use $\eta=e^{-\tau}\le1$, $Z_t/Z_0\le1+2K\eta^2$. The resulting bound is at most $(2+10K)P\eta$. If only size is needed and $S\le\delta^2P$, choose $k=a/\delta$ in the first estimate.

## 3. Keeping the second row on the same family

By [the weighted identity](SeaChiral/Height.lean), $d_t\omega_t^2\|k_cE_c\|^2\le H_c$ for an independently synthesized right row. On $c^2\le d^2<1$ the reciprocal of $\omega_t$ is bounded by $b=\sqrt{t^2+d^2/(1-d^2)}$. Equation (3) gives the pointwise estimates $|A_c|\le b H_c$ and $V_c\le 2 b H_c$. Changing the vacuum adds at most $b H_c$ to the second bound. Sum over any chosen subset and integrate $bH$ to get [the common low-window bound](SeaChiral/Narrow.lean). There is no selection or simultaneous diagonalization of a basis inside a repeated height.

## 4. Restoring the physical scaling

For a centered physical pair, multiply the unscaled coefficient by $1-m$ as in [Source (1)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md). The increment inequality for a decreasing scalar in $[0,1]$ adds at most $t$ times the simultaneous size bound, also when $Z_0/Z_m$ has already been inserted. For an uncentered pair the unit contact is separate. If its rows have squared norm at most $aP_N$, the sum of its bare absolute entries over heights is at most $aP_N$ by Parseval and Cauchy. Its raw variation integral is at most $aP_N(Z_t-Z_0)$ by monotonicity of $d_m$. The changing divisor adds at most the same amount. These last assertions are elementary applications on paper. They retain the original contact argument. No mass inverse, replacement of an equation incidence or independent redraw is involved.
