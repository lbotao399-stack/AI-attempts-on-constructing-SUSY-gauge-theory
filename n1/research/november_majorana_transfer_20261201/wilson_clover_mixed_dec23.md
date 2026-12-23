# Signed measurements mixing a local clover with a long Wilson line

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, D01, D04, D06 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the fields](wilson_clover_target_dec23.md) and
[the local law (1)–(4)](wilson_clover_planes_dec23.md) through
**9f1ce88f71641001566770adb2c7394cbcc12508**.
The signed normalization is [tile (1)](wilson_clover_tile_dec23.md).
For a scalar function $H$ write its integrated absolute
value as $\int |H|\,|p|\,d\mu_{\rm g}/Z_1$.
This positive measure need not have mass one.

## 1. The matrix at a mixed pair

For an equation and an ordinary row write
$$
 M_{ij}=v_i^T C^{-1} v_j,\qquad
 M^*_{ij}=G_{ij}^*\int f_i(X)^T C^{-1}f_j(X)\,d^4X .
$$
Here $G^*$ is the following bilinear pairing of labels.

* For two local columns take [planes (1)](wilson_clover_planes_dec23.md)
  including the two-form metric.
* For two rays take the color metric at equal anchors,
  zero otherwise.
* For one local column and one ray take zero.

Then for every fixed finite set of anchors, uniformly
in the mass, the two profiles and all allowed sides,
$$
 \boxed{\frac1{Z_1}\int |M_{ij}-M^*_{ij}|\,
                    |p|\,d\mu_{\rm g}\le C\delta,\qquad
                         \delta=\beta^{-1/60}.}                     \tag{1}
$$
In particular arbitrary fine gauge multipliers of modulus
at most one are permitted in the error. This is stronger
than computing a single expectation by gauge invariance.

Take the intersection of $G$ in tile §1 with (2)–(3) of
planes. Its complement has mass at most
$$
                   C\delta_N+e^{-c V_T\delta^4}                     \tag{2}
$$
by tile (1), since $\ell/L=o(\delta^4)$. On the intersection
all $\|v_i\|_2$ are bounded by a constant by the energy
bound and the bounded norm of the polar and ray columns.
Everywhere the bound is $C\sqrt\beta$.
For two local columns, bad and omitted sites cost
$C\delta^2$ in the sum, including the dropped means.
Freeze the product profile on each good box at cost
$CaL$ by the same energy bound. Apply the last line
of planes (2), undo freezing and use quadrature. This
proves (1) for local pairs. For two rays at equal anchors
the transport cancels pointwise and only quadrature remains.

## 2. A bounded-degree comparison for a singular array

For a polar column replace the polar array on this step
by the following polynomial in the original clover entries.
Choose $B_0=C_0'\beta$ so that $0\le YY^T+\delta^4 1\le B_0 1$
everywhere. Take $J=\lceil\beta^3\rceil$ and
$$
  \widetilde P=B_0^{-1/2}
     \sum_{\substack{0\le r\le J\\\text{binomial series}}}
       4^{-r}\binom{2r}{r}
       \left(1-\frac{YY^T+\delta^4 1}{B_0}\right)^r Y .
$$
In singular coordinates every multiplier is nonnegative
and bounded by the sum to infinity,
$s/\sqrt{s^2+\delta^4}\le1$ at singular value $s$.
The tail is at most
$C B_0\delta^{-4}\exp[-J\delta^4/B_0]$ by the
geometric sum and $\|Y\|\le C\sqrt\beta$.
For $\sigma(Y)>2\delta$ the infinite sum differs from
the polar factor by at most $C\delta^2$. At all other
sites use the bounded norms. By planes (2)–(3), outside
(2) the resulting row error in counting norm is at most
$C\delta$. This is enough for (1) with one ray and one
polar column. The bounded replacement is only used in
the integral estimate.

Expand the finite polynomial into products of matrix
entries on a bounded number of links around the site.
The total number of factors per term is at most $C(J+1)$
and the sum of absolute coefficients at most
$\exp(C(J+1)\ell)$. Indeed each clover contains a fixed
number of four-link products or inverses with coefficients
bounded by $C\sqrt\beta$, and each multiplication of
two arrays has a fixed number of intermediate indices.
The same bounds hold for the linear array with no
replacement. All factors act in a fixed representation.
No expansion in $1/g$ is used.

## 3. A second moment in the original signed integral

Use [the path estimate (1)](wilson_radial_series_dec23.md),
blob **164d1dd6b19f20b6df56cfbadb0b0261d976a9f5**,
without observed edges. Its sufficient sign condition
$Z_2/Z_1\le2$ holds by [subdivision (3)](wilson_subdivision_window_dec23.md),
blob **901d0f5a97f377696a7683abc60a3d852c5825e1**.
The hypotheses on periods are those of
[the radial limit §2](wilson_radial_limits_dec23.md):
the proof uses comparability of $\beta$ and $\log N$,
the compact lift and the two spin traces. Here $N$ is a
multiple of 36, and $a$ enters through the compact lift,
$M=\lceil a^{-1/4}\rceil$, $\eta=1/M$ and
$B=\lceil\beta^6\rceil$. No divisibility of $j$ by five
is used in that argument. A fixed fundamental link entry
is a monotone carrier of length one. With $w$ such
entries at the two endpoints the strip argument costs at
most $C^{1+w}$ before the gain. In detail, carry each
fundamental matrix once across the cuts of either real
transfer, reversing if necessary. Its dimension is two
and the bound per carrier is constant as in [cell
strips (1)–(3)](wilson_cell_strips_dec22.md). The
continued strip uses only the designated private axial
interval and all these entries are off that interval.
There is no Fourier sum on the local entries.

For a local column and a ray take the absolute square
of the mixed entry after §2. Hold the second position
$X'$ fixed and vary $X$ with weight $a^4$. With $Y_0$
the fixed anchor, exclude $|X-Y_0|_\infty<C_1\eta$
and the cases in which $(X+Y_0)/2$ is within $C_2\eta$
of the straight segment from $Y_0$ to $X'$. Here $C_2$
is larger than the fixed path rounding constants and
$C_1$ can be taken still larger. The cost in volume is
$C\eta^3$ by [geometry §2](wilson_radial_geometry_dec23.md).
Off these cases a middle step of the first ray has
a straight run of at least $c\eta^2/a$ bonds on an axis
of maximal displacement. It avoids the second ray
and both finite endpoint patches by the distance
exclusions and lies on the first path only once by
monotonicity. This supplies a private run of $B$ bonds
for all sufficiently small $a$. Apply the strip bound
after expansion on this good set of **positions**.
On the exceptional positions use the pointwise bounds
$C\sqrt\beta$ before expanding and the absolute mass
bound in tile §1. Writing $\widetilde M$ for the entry
after replacement, this gives
$$
  \frac1{Z_1}\left|\int|\widetilde M|^2p\,d\mu_{\rm g}\right|
      \le C\beta\eta^3+\exp(C(J+1)\ell-c B/\beta) .
$$
For two rays with different anchors apply geometry §4
instead, with the two other paths at $X'$ fixed. It
gives the same bound with $J=0$ and without $\beta$
in the first term. These estimates include conjugate
matrix elements.

To replace $p$ by $|p|$ in the last integral, use
$|\widetilde M|^2\le C\beta$ **before expansion**, paying
at most $C\beta\delta_N$ by (2) of the signed theorem.
The right side with this error tends to zero faster than
every inverse power of $\beta$. Apply Cauchy–Schwarz
and restore the polar factors by §2. This proves (1).
The sign comparison would not pay for the absolute
coefficient cost of the high-degree polynomial.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
