# Absolute summation with every retained scale in the same coefficient

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C18 and C14.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [coherent columns (1)](overlap_joint_roots_dec24.md)
and [the chain (1)–(4)](overlap_joint_kernel_dec24.md)
through **0a4c8986fbd24223874ce3636b53267033508bfd**.
In particular $a/\sqrt\ell\le m\le a$, $G=mD_m^{-1}$,
$\ell=1+\log\beta$, $\epsilon=10^{-8}$, every ambient
exponent $i\ge j$ and all retained levels through $J\le i$
are allowed. No condition is placed on the order in which
the depths and four-periods increase.

## 1. Joint test

Use a list of unit tags of the chain, including any of
its additional fine spectators, and nonnegative exterior
radii $r_p$ summing to at most $R$ in each of the two
lists. Use both chiralities, all coincidences and all
bounded joint gauge tests of supremum at most one.

In the same calculation one may include the [six local
clovers, row polar columns and rays](overlap_clover_target_dec23.md)
as fine tags on their prescribed compact lift, with their
unit spin profiles and original $a^2$ in $v_p$. In this
case take $i\ge j+c_0$ with the fixed margin required in
[local projection (1)–(2)](overlap_clover_projection_dec23.md).
Denote its common exceptional set by $\mathcal B$ and
use the empty set if these tags are absent.

Let $H$ denote the normalized exponential in chain (2)
before gauge integration. Record each **fine ordinary**
pair by its singular value of $|D|$ as in [marked
coefficients (1)–(2)](overlap_clover_bands_dec23.md).
The mixed and independent noise terms carry the empty
list. Multiply lists by unordered union. Write $H_0$
for the exponential retaining the exact mixed and noise
terms and dropping only the fine ordinary block. Here
the subscript denotes zero such pairs, not zero sea mass.
Use $\|\cdot\|_{r,\mathrm{var}}$ for the sum of the
variations of coefficient measures in these lists times
the products of the corresponding radii. Then
$$
 \boxed{\begin{aligned}
 \mathbb E_m\|H-H_0\|_{r,\mathrm{var}}
                       &\le C_R\beta^{-\epsilon/32},\\
 \mathbb E_m\big(\|H\|_{r,\mathrm{var}}+
                    \|H_0\|_{r,\mathrm{var}}\big)&\le C_R,\\
 \mathbb E_m\|H_{\ge n}\|_{r,\mathrm{var}}&\le 2^{-n} C_{2R}.
 \end{aligned}}                                                     \tag{1}
$$
Here $H_{\ge n}$ denotes the degrees from $n$ upward.
The constants do not depend on the number of tags,
number of levels, widths, periods, or number of sites
tested in the square sums. The first estimate concerns
the full fine surplus. In particular it does not discard
a noise pairing when the two tags have the same site.

## 2. Row bounds

By roots (1), on each tree tag, with $p$ now the moment
order,
$$
  \|\|v\|\|_{L^p(\mathbb P_m)}\le C\sqrt p\quad(p\ge2),\qquad
  \mathbb E_m\|G C^{-1}v\|^2\le C\ell^2\beta^{-\epsilon/8}.
                                                                    \tag{2}
$$
The clover and ray tags also satisfy (2). Indeed off
$\mathcal B$ their counting norms are bounded, and their
projections through $\beta^{-1/10}$ have norms at most
$C\beta^{-1/60}$ including after the charge action. The
complementary spectral multiplier costs at most
$m\beta^{1/10}$. Everywhere their norms are at most
$C\sqrt\beta$, while $\mathbb P_m(\mathcal B)\le
Ca^{1/3}\beta^3\le C e^{-c\beta}$. For all $p\ge2$ use
$\sqrt\beta e^{-c\beta/p}\le C\sqrt p$.
The square sum of the noise rows is at most
$(\sqrt3-1)^{-2}$ by chain (3).

For two ordinary tags and the spectral projections
$\Pi_\rho$ of $|D|$, the total mass of a fine pair is
at most
$$
 \sum_{\rho\ {\rm singular\ values}}
       |a v_i^T\Pi_\rho D_m^{-1}C^{-1}v_j|
       \le (a/m)\|v_i\|\,\|G C^{-1}v_j\| .
$$
Use orthogonality on $\overline v_i$ and $G C^{-1}v_j$
at fixed links. Thus its $L^{4/3}(\mathbb P_m)$ norm
is at most
$$
                    C(a/m)\ell\beta^{-\epsilon/16}                 \tag{3}
$$
by Hölder with exponents four and two. No independence
of either column from the inverse is required.

## 3. A bound on every remaining minor

Keep any $2k$ distinct tags in their original order.
The same argument works if the fine ordinary block is
multiplied by $\theta\in[0,1]$. At fixed links define for
each tag $p$
$$
 L_p^2=(1+a/m)\|v_p\|^2+
           \sum_{\substack{1\le l\le J\\\mathrm{births}}}
                                  \|u_{p,l}\|^2 ,
$$
where the noise columns vanish on equation and spectator
tags. The total variation of this coefficient is at most
$$
                              e^k\prod_{p\ {\rm selected}} L_p .    \tag{4}
$$
To see this, write the exponent skew form as a pullback
of a direct sum of unit two-dimensional skew pairs.
Use a mixed summand with matrix
$$
 \begin{pmatrix}0&C^{-1}\\-(C^{-1})^T&0\end{pmatrix}
$$
and the equation and ordinary rows in its two respective
copies. Take a separate $C^{-1}$ on every birth, using
the columns $u_{p,l}$. These matrices are unitary and
skew. For the final summand split $CD_m$ by $\rho$ as
in marked coefficients §1. An inverse skew pair of
singular size $\sigma=\sqrt{m^2+(1-m^2)\rho^2}$ takes
the two ordinary row entries in that basis times
$\sqrt{\theta a/\sigma}$, with the negative unit skew
pair. This sign is retained before taking absolute values.
Thus the squared norm of every row in the direct sum is
at most $L_p^2$. Mark the last summand by its own $\rho$,
including $\rho=0$.

Divide each row by $L_p$, the zero case being immediate.
The sum of squared column lengths is at most $2k$.
The exterior expansion selects $k$ distinct pairs. Each
determinant is at most the product of the $2k$ column
lengths. Bound the product in each pair by half the
sum of the two squared lengths. The sum of the products
of these new pair weights over $k$-subsets is at most
$k^k/k!\le e^k$. Grouping equal lists cannot increase
variation. This proves (4), even with repeated singular
values and additional labels for the noise births.
The grouped identity is basis independent by the
exterior power of each skew form.

For any fixed $p\ge1$, the $L^p(\mathbb P_m)$ norm of the
coefficient variation in (4) is at most
$$
                         [C\sqrt{pk(1+a/m)}]^{2k}                 \tag{5}
$$
by (2) and Hölder at $2kp$ on each row. At $k=0$ take
one. Using an absolute Wick expansion at this stage
would introduce a further pairing count.

## 4. The whole series

Differentiate the exponential in $\theta$ before
integrating this parameter from zero to one. Each
coefficient of degree $2k>0$ is now a sum over at most
$\binom{2k}{2}$ choices of one fine pair and a remaining
coefficient on $2k-2$ tags. Use (3), (5) with $p=4$
and submultiplicativity of list variation. The sum of
the products of radii over subsets of size $2k$ is at
most $(2R)^{2k}/(2k)!$. The contribution at degree $2k$
to the difference in (1) is therefore bounded by
$$
 C(a/m)\ell\beta^{-\epsilon/16}
 \frac{(2R)^{2k}}{2(2k-2)!}
              [C\sqrt{(k-1)(1+a/m)}]^{2k-2}.
$$
For $l=k-1>0$ use $(2l)!\ge l!\,l^l$.
Summation gives
$$
 C_R(a/m)\ell\beta^{-\epsilon/16}
                     e^{C_R(1+a/m)}
                \le C'_R\beta^{-\epsilon/32}.
$$
For $H_0$ the $a/m$ in (4),(5) can be dropped.
The same factorial inequality then bounds its entire
sum by $e^{C_R}$. Doubling all radii proves the last
line of (1). Finite exhaustion gives countable lists
with summable radii, since the coefficient bounds also
control the sum involving any omitted tag.

These estimates hold before cancellations of the original
gauge integral. Pushing the coefficient measures to any
measurable gauge observations at any retained levels is
contractive in variation, as is coarsening the spectral
lists. In undivided units a four-slot zero space can
supply a factor $m^2$ against two factors $1/m$. The
calculation has included this and the larger saturated
products at the common positive mass. It does not take
a supremum over all link-dependent rows inside the
integral or establish an all-surplus bound at $m=0$.
The local clover tags here have the elementary field
powers. The physical current has two additional inverse
powers of $a$ as in [the current test](overlap_clover_current_dec23.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
