# Two ordered gauge derivatives through zeros of the body

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original body](overlap_neutral_decay_target_dec24.md)
and [the retained matrix](overlap_neutral_decay_changes_dec24.md)
through **a1758eac1092beb52f6a401792a049b90c2c8ce2**.
Keep target (1)–(3). All mass and period bounds include $m=0$.

## 1. Nonnegative functions on a rotation circle

For a nonnegative three times continuously differentiable
$2\pi$-periodic function $f$ put $M=\|f''\|_\infty+\|f'''\|_\infty$.
Integrating only over its positive set in one period,
$$
 \int_{f>0}\left(\frac{|f'|^{9/4}}{f^{5/4}}
                   +\frac{|f''|^{9/8}}{f^{1/8}}\right)dt\le C M .    \tag{1}
$$
The constant case is immediate. Otherwise Taylor's upper
bound at increment $-f'/M$ gives $|f'|^2\le2M f$.
The first integrand is at most
$(2M)^{5/8}|f'|f^{-5/8}$. On a component of $\{f'\ne0\}$
of length $l$ the integral of $|f'|f^{-5/8}$ is at most
$8(\operatorname{osc} f)^{3/8}/3$. Since $f'$ vanishes
at its two ends, Rolle's theorem gives
$\sup |f''|\le Ml$ there, so $\operatorname{osc}f\le Ml^3$.
The sum of $l^{9/8}$ is bounded by $(2\pi)^{9/8}$.

For the second integrand consider $hM/2<|f''|\le hM$
for $h=1,1/2,1/4,\ldots$. Partition the circle into at
most $C/h$ intervals of lengths between $h/16$ and $h/8$.
On each interval meeting this level, $f''$ has constant
sign and modulus at least $hM/4$. For positive curvature
use $f\ge(hM/8)|t-t_0|^2$ on it, where $t_0$ minimizes
$f$ on the closed interval. For negative curvature compare
with the endpoint chord plus $(hM/8)$ times the product
of distances to the ends. The latter product dominates
the square of the smaller distance. In either case the
integral over the level in this interval is at most
$C hM h^{3/4}$. The sum over the intervals and the dyadic
levels is finite with the bound (1).

## 2. Undivided estimates in the actual coordinates

Use probability Haar for all the coarse links and the hard
group variables $\exp X_e$ of [freeze §1](overlap_neutral_decay_freeze_dec24.md),
writing their product as $dU$. Let $w_\beta$ be the density
of the original gauge product relative to this Haar product,
and put
$$
      f=w_\beta p,\qquad
      g=w_\beta[\chi_{b,u}\chi_{b,v}]\mathcal P_\varnothing .
$$
Here the two retained labels are ordered as shown, and
$\mathcal P_\varnothing$ is the polynomial of
[paths (1)–(3)](overlap_growing_pins_paths_dec24.md),
blob **81d139c8e464b63490fcc3609d666cc1e866d064**.
Thus $g=f B_{uv}$ on $f>0$, and $|g|\le6 f$ everywhere
by [output §2](overlap_growing_pins_output_dec24.md).
At fixed finite cutoff these functions are smooth by the
Wilson gap on a neighborhood of the closed support,
the undivided polynomial and the flat zero extension
of the gauge factors. Here $Z=\int f\,dU$.

Use an ordered list $I$ of unit left rotations at individual
coarse or hard group coordinates, and $\partial_I$ for their
derivatives in the given order. A coarse rotation keeps all
hard group variables fixed. For $0\le k=|I|\le4$,
$$
            Z^{-1}\int (|\partial_I f|+|\partial_I g|)\,dU
                   \le C_k (1+\beta b^{12})^k .                    \tag{2}
$$
To see this, differentiate before the fine Berezin integral.
In the descending frames $Q_b$ is constant. Each nonempty
block of derivatives on the precision inserts the form
$\lambda^T C(\partial_A D_m)\lambda/2$. The block estimate
in [changes §1](overlap_neutral_decay_changes_dec24.md)
extends to four marks by the same product rule and
Wilson resolvent insertions. Each unit motion changes
a stencil of bounded operator norm within one cell and
its nearest neighbors, even for a whole coarse interface
by bounded incidence. For any nonempty block keep the
exponential in distances of the ends to its first mark,
dropping the other marked distances. The absolute sum
of its entries is bounded by $C_k b^8$ from two cell
slot counts and the fixed exponential sums.

Each gauge logarithm derivative has at most $C_k b^4$
face terms of cost $C_k(\beta+1+s_f^{-C_k})$, where
$s_f$ here denotes the margin of the indicated face as
in [lift (1)](overlap_growing_pins_lift_dec24.md).
Use the [angular estimate (1)](overlap_collar_rotations_dec20.md),
blob **ba8a4f4d97f1eb172060d15c3628e468d742a527**.
Off the rough set the inverse margin is bounded. On that
set even a fixed product of repeated margin powers costs
at most a constant times the single exponential allowed
on that face by [locality §4](overlap_growing_pins_locality_dec24.md).
Now apply locality (1) and §4 with the original retained
slots if present and the at most eight fine slots of the
insertions. Absolute coefficient bounds are unchanged by
the field-order signs. These estimates give (2), with
room in its exponent. They include fine saturations
on $p=0$.

## 3. Logarithm and quotient on the positive support

Use the full probability $f\,dU/Z$. For $k=1,2$ put
$p_1=9/4,\ p_2=9/8$. Uniformly in all locations and axes,
$$
 \boxed{\displaystyle
       \|\partial_I\log f\|_{p_k}+
       \|\partial_I B_{uv}\|_{p_k}\le C(1+\beta b^{12})^k .}          \tag{3}
$$
First use (1) on the flow of a single unit left rotation,
or simultaneous unit rotations at two distinct links,
applied to $f$ and $6 f\pm\operatorname{Re}g$,
$6 f\pm\operatorname{Im}g$. All these functions are
nonnegative, at most $12 f$. Use the following scaling suggested by OpenAI Codex
GPT-6 /root/heat_audit. Put $K=1+\beta b^{12}$ and evaluate
each function along the flow at time $t/K$, multiplying
by a fixed smooth nonnegative cutoff supported in
$(-\pi,\pi)$, at most one and equal to one on $[-1,1]$.
Apply (1) after this multiplication, retaining only
$[-1,1]$ on the left. At zeros of a smooth
nonnegative function its first and second derivatives
along the flow vanish almost everywhere on the zero set.
Indeed the first vanishes there and the zeros of nonzero
second derivative are isolated on each circle.
Thus replacing the denominator by the corresponding
power of $f$ costs at most a constant. Bound $M$ for
each circle by a constant times the integrals of the
absolute derivatives of orders two to four on it, by
the fundamental theorem of calculus. After integration in Haar and division
by $Z$ this costs at most $C\sum_{\substack{0\le j\le4\\\mathrm{derivative\ orders}}}
K^{-j}K^j$ with $j$ counting derivatives of the rotated
function, by (2), Fubini and invariance at every flow time.
On the left the power of the order-$k$ derivative brings
$K^{-kp_k}$ on $[-1,1]$. Hence the norms of the order-$k$
flow derivatives of $f,g$ divided by $f$ in $L^{p_k}$
are bounded by $C K^k$.

Use polarization for two derivatives. On the same link
normalize the sum of the two axes before applying the
circle bound, and add half the commutator for the ordered
derivative. This is a first derivative with bounded
coefficient in the sphere norm. Products of two first
ratios are bounded in $L^{9/8}$ by Hölder. The quotient
and logarithm rules, with $|B_{uv}|\le6$, prove (3).

The same argument shows that all derivatives of $f$ of
orders one and two vanish almost everywhere on $\{f=0\}$
for Haar measure. For a smooth retained coefficient
dominated by a constant times $f$, apply this also to
the two nonnegative combinations of each real part.
Thus after disintegration, identities obtained by dividing
the first two differentiated retained integrands by $f$
on its positive set are valid for almost every coarse
array with positive body. This argument does not license
division of independent fine coefficients by $f$.

On $|X_e|\le1$ the hard coordinate derivatives of orders
one and two are combinations of group derivatives with
smooth bounded coefficients, including differentiated
coefficients. One can multiply these coordinate operators
by fixed cutoffs supported within the chart for use
elsewhere. No estimate on a derivative of the hard
logarithm at its antipode is required.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
