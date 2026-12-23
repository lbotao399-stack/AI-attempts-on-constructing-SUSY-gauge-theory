# Joint gauge paths with the true moving sea mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, D01, D04 and D10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Keep the [original vacuum, sign and inputs](overlap_thermal_rows_target_dec23.md),
$0\le m\le1$, $\ell=1+\log\beta$, $s=\ell^{33}\beta^{-3/2}$,
$L=\lceil\beta\ell^2\rceil$, $V=N^4$, $A=N^3$.
All references below use the specified main.

## 1. The conditional information at the mass in the action

Let $X_j$ be the interval of length $L$ of [conditional
information §3](overlap_spatial_information_dec22.md), blob
**1a2c0a7e12811a90cb1242599fe0381d7816658d**. It has all
internal axial links and all transverse links in the interior
slices. Let $d_m(X_j)$ be the relative entropy of the conditional
law of $X_j$ given the full exterior under $\mathbb P_m$ with
respect to the pure conditional at the same exterior, averaged
in $\mathbb P_m$. We claim, for any axis and every start,
$$
                d_m(X_j)\le C A\beta^{-1/8}\ell^{40}.                \tag{1}
$$
The cited proof compares to mass $\exp(-N^2)$. Its likelihood
assumption need not hold at our positive sea mass. Here are
the changes giving a comparison at that mass itself.

* By [pressure (1)](overlap_corner_pressure_dec19.md) and Jensen,
  $D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})\le C Vs$
  uniformly. Use $M=\Gamma D_m$ in [the local filter (1)–(7)](overlap_spatial_filter_dec22.md),
  blob **fab514213ca0ba8c9ecff284d84b747e0d55108b**. Keep its
  $T=\beta^6$, $\omega=s^{1/4}$, and, writing $A_0$ for the
  quantity called $a$ in filter (1), set
  $D_*=A_0+V(1+\log T)/T$. Since $p_m\ge p_0$, the same
  vacuum lower bound $Z_m/Z_{\rm g}\ge e^{-CV}$ holds.
  Take $v=\max(m,e^{-T})$. Then
  $0\le\log(Z_v/Z_m)\le C D_*$ by [volume sources (1)](overlap_volume_sources_dec22.md),
  blob **e55d616d4204ad3d3bd44ba03aaf108faf4c2dfa**.
* For filter (2) use [rectangle moments (1)](overlap_rectangle_moments_dec13.md),
  blob **f4fdf8bd73c92870a4a1088abc7c4c8304ed86d8**, under
  $\mathbb P_m$. Its common event covers every mass here.
  Apply the stated fourth-power count there as in filter §1
  to the **massless** matrix $\Gamma D$ on the resulting
  fields. Since $|D_m|\ge |D|$, this gives the required count
  and trace of the decreasing filter for $M$. The exceptional
  probability remains $\exp(-V\beta^{-1-1/440})$.
  The remaining column proof uses $\|M\|\le1$, the uniform
  sign truncation and the same convolution estimates. All hold
  with the sign coefficient $(1-m)/2$ and the diagonal
  $(1+m)\Gamma/2$. Thus the product restriction and the trace
  norm in filter (7) have the same bounds.
* In [the determinant expansion (1)–(5)](overlap_spatial_expansion_dec22.md),
  blob **c8f87d9d6ac55c140a69ce9b9986348e2a412ed9**, all
  auxiliary shifts, degrees, phase masks and local ranges
  are unchanged. The change in (4) is to replace $p_{e^{-T}}$
  on the right by $p_v$. Indeed the perturbation after
  eliminating the auxiliary blocks still has norm at most
  $e^{-3T}$ at the indicated large separations. Each singular
  value is at most
  $$
        \sigma_i(D_m)+e^{-3T}\le (1+e^{-2T})\sigma_i(D_v).
  $$
  The product costs at most two since $V e^{-2T}\to0$.
  On integration use $Z_v/Z_m$ above. The short-degree
  estimate uses the clip at $m$ and its own $Z_m$ from
  pressure (1). The error of the final sign polynomial
  costs $C V e^{-c k\lceil V^2\rceil}$ before division, with
  $k$ the expansion's range parameter. Thus (5) gives an
  integrated error at most $e^{-cD_*}$ in original units.
* [The separated rank count (1)](overlap_spatial_separation_dec22.md),
  blob **f602a64523044c3211d3535c1275aff49fde79a9**, uses the
  same ranges and degree limits. Apply conditional information
  §§1–2 with this expansion and $P=\mathbb P_m$ compared to
  **itself**, so that its density cost $h_P$ is zero.
  At separation $D'\ge\beta\ell^2/4$ this gives the upper
  bound on the conditional mutual information
  $$
       C\left[V e^{-c\omega D'}+\log V+
           \frac{r}{D'}(\ell K+\beta K')\right],
  $$
  with $r=\lceil C_1\ell/\omega\rceil$, $K=\lceil C_2 Vs\ell\rceil$
  and $K'=K$ below $\beta^{12}$, $\lceil C_2D_*\rceil$
  above and at that value. The added $e^{-V^2}$ in the
  comparison law covers its zeros, with the exceptional
  integral paid by $V^2 e^{-cD_*}$.
  The binary interleaving and chain rule (6) there give
  after averaging starts and dividing by $A$ the bound
  $$
      C\left[Ls+\frac{\log V}A+
        \beta r\ell\,K/V+\beta^2r(D_*+1)/V\right]
                 + C\sum_{p\ {\rm levels}}D'_p e^{-c\omega D'_p}
           \le C'\beta^{-1/8}\ell^{40},
  $$
  where $D'_p=2^p L$ up to the last cut. In particular
  $\beta r\ell K/V\le C\beta s^{3/4}\ell^3$ and
  $(D_*+1)/V\le C(\ell/\beta^6+1/N)$.
  There are $O(\ell)$ levels below $\beta^{12}$.
  Translation and the diagonal sign change that restores
  a translated spin seam give (1) at every start. That
  change of variables has determinant one on twelve slots.

## 2. A common disjoint subdivision

Observe any $q$ straight axis products $W$ with disjoint
fine bonds and lengths at least $L+2$, each using an
interval of length at most one period. They may meet at
vertices. For product probability Haar $dg$,
$$
 \boxed{\displaystyle
   \sup_{\|F\|_\infty\le1}
      \left|\mathbb E_m F(W)-\int F\,dg\right|
                    \le C q^{3/2}\beta^{-1/16}\ell^{20}.}            \tag{2}
$$
This includes full windings. To prove it telescope, holding the
other products fixed as arguments and centering in the designated
product. In the interior window of $L$ slices on this product
free the axial bonds internal to the window on transverse lines
of even coordinate sum. Given everything else the pure conditional
is a product as in [transverse §2](overlap_thermal_rows_transverse_dec23.md).
By the chain rule the full conditional entropy for this subset
is bounded by (1). Translate the list transversely, with the
designated line of even parity. Consider the free lines that
any of the $q$ products uses in this window. There are at most
$q$ of them and under the translations each free line belongs
to a fraction at most $2q/A$ of the lists. At fixed exterior
the divergence of a subset marginal from the product reference
is bounded by the sum of its chain increments in a common order
on **all** lines. This follows by convexity on averaging out
the other preceding lines. Averaging over translations and the
exterior therefore costs at most $Cq\beta^{-1/8}\ell^{40}$.
The original centered expectation is unchanged by translation.

By the entropy inequality for variation distance, replacing this
marginal by the pure product costs at most
$C\sqrt q\,\beta^{-1/16}\ell^{20}$. The designated line is
now independent of the other used lines at fixed exterior.
No other product uses any of its internal bonds, by disjointness.
At least $L/4$ bonds are good there except at cost $C/\beta$:
a failure needs an incident large deficit, and (1) of transverse
and translation give expected deficit at most $C/\beta$ on any
one face. The good-bond test depends only on the exterior.
Thus [straight products (2)](overlap_straight_grid_dec22.md)
gives an additional cost at most
$C\beta^{3/4}e^{-c(L/4-1)/\beta}+C/\beta$. Haar invariance
absorbs the end factors. Sum over the designated products to
get (2). For large right side one may always use two.

In a finite physical list subdivide overlapping collinear paths
at all endpoints. A repeated interval uses the same variable,
and reversing it uses the inverse. Every fixed positive physical
length eventually exceeds $a(L+2)$. Haar convolution gives the
same joint prescription before and after further subdivision.
No one-site translation assertion here concerns a terminal top
law at a fixed origin.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
