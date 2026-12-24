# Changing the event under the original Majorana weight

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C18 and D01.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Take the [thermal data](overlap_current_flow_target_dec24.md)
through **94c78cde1cc64481adfb6f018bb788799f24b28a**,
with $\beta/\log N$ in a compact positive interval.
Take a mass $0\le m\le1$. For increasing singular slots
$\sigma_j(D_m)$, define as in [every deletion](overlap_frequency_sources_dec20.md)
$$
       p_m^{[k]}=\prod_{\substack{k<j\le12V\\
                          {\rm singular\ slots}}}\sigma_j(D_m)^{1/2},
              \qquad 0\le k\le12V .
$$
The empty product is one. In particular $p_m^{[0]}=p_m$.
There is a smooth invertible map $\Psi_m$ preserving the
open gauge support in both directions such that, uniformly
in the mass, rank and measurable event $\mathcal A$,
$$
 \boxed{\begin{aligned}
 \|\Psi_m U-U\|_\infty
      &\le C\ell^C\beta^{-3/2+9/50000},\\
 Z_m^{-1}\int_{\mathcal A}p_m^{[k]}\,d\mu_\beta
      &\le e^{C k\ell+C V\beta^{-3-2/10^8}}
                      \mathbb P_{\rm g}(\Psi_m^{-1}\mathcal A)^{1/2}.
 \end{aligned}}                                                     \tag{1}
$$
This is a large-deviation comparison. Its extensive cost
does not give a bounded density ratio. In particular we
use the right side on rare events only.

## 1. Massive seeds in the same flow calculation

Use [the bands (1)](overlap_folded_bands_dec24.md) and
[the scalar (2)](overlap_thermal_flow_comparison_dec24.md)
of main **ecbd69174f58de0c81351b4601b8668d4b899e75**.
Let $h_*$ be the largest dyadic length through
$\beta^{19/25}$, $s=1/h_*$ and
$$
 \begin{aligned}
 F_s^{(m)}&=\operatorname{Tr} f_s(|D_m|),\qquad
 W_s^{(m)}=F_s^{(m)}-F_{s,\mathrm f}^{(m)},\\
 L_1^{(m)}&=f_1(|D_m|),\\
 L_h^{(m)}&=-\int_{1/h}^{2/h}
       \left(\frac{y^2}{m^2+(1-m^2)A^2+y^2}\right)^3
                         \frac{dy}{2y}\quad(2\le h\le h_*).
 \end{aligned}
$$
The free subscript means identity links in the same period.
We use the diagonal spin and color traces after free
subtraction. The sum over lengths and sites is $W_s^{(m)}$
by differentiation in $y$, with the original quarter logarithm.
All analytic continuations below use the displayed expression
in $A^2$ and inverse reverse hops.

Here are the checks on the changed input to
[the finite expansion](overlap_folded_depth_dec24.md).

1. The integrand is positive semidefinite on real links.
   Its free diagonal trace costs $C h^{-4}$ since
   $|D_{m,\mathrm f}|\ge|D_{\mathrm f}|$ and the free
   count is unchanged. This also gives the one-sided bound
   on each missing fraction of a box in [patches §2](overlap_folded_patches_dec24.md).
2. For $m<1$ write
   $z=\sqrt{m^2+y^2}/\sqrt{1-m^2}$. The cube under the
   integral is
   $$
          \left(\frac{y^2}{m^2+y^2}\right)^3
                            \left(\frac{z^2}{A^2+z^2}\right)^3 .
   $$
   When $z\le1/2$ take a dyadic $d$ with $1/d\le z\le2/d$,
   $d\le h$ (round $1/z$ up). The length-$h$ domain
   restricts to the length-$d$ domain. The prefactor is
   at most $C(d/h)^6$, since then $m^2\le1/5$.
   Thus [band (5)](overlap_thermal_flow_bands_dec24.md)
   gives $C\ell^C h^{-4}$ per site and $C\ell^C h^{-3}$
   for one translated derivative of the sum with arbitrary
   fixed site weights of modulus through one. For $z>1/2$
   the denominator at real spectrum is at least $1/5$,
   as $m^2+y^2>\tfrac14(1-m^2)$ and $m^2\le m^2+y^2$.
   Fixed contours around $[-1,1]$ in the $A$ variable give
   $C h^{-6}$ for both bounds, including $m=1$. Indeed
   the scalar multiplier is bounded there by $C y^6$
   on a sufficiently thin fixed complex neighborhood,
   every varied hop has bounded rank, and the derivative
   of $A$ is trace class with bounded trace norm by
   the two Wilson contours. At $h=1$ the same calculation
   applies to the logarithm and rational terms with
   $1+m^2+(1-m^2)A^2$ in the scalar. The contours work
   at complex fields of the heat domains by the small
   operator perturbation of the identity-link kernel.
3. The seed and its translated derivatives have
   [locality (2)](overlap_folded_locality_dec24.md)
   with length $h$. The resolvents for $d\le h$ allow
   conjugation at exponent $c/(h\ell)$ on the analytic
   domains, $c/h$ at real fields. The fixed contours
   allow a fixed exponent. Every derivative again inserts
   a varied hop into a chain of these inverses. This also
   proves the period comparison in patches §2. Gauge
   invariance, translation with seam signs, reversal of
   all axes by chirality and reality are preserved by
   functions of $A^2$. The centered diagonal vanishes
   together with its first derivative at identity, by
   the same global color rotation.
4. In [force (1)–(3)](overlap_folded_force_dec24.md) use
   these same massive gradients throughout. The derivative
   estimate in item 2 gives the force bound. On the
   smoothing-one ball of radius $c/(h\ell^2)$ Cauchy and
   the symmetry of the Hessian in logarithms give the
   row and column bounds $C\ell^C h^{-2}$. Its linearization
   is again even in bond midpoints and kills gradients
   by item 3. The second spatial moment is bounded by
   $C\ell^C$ by cutting at $h\ell^4$ and using the derivative
   tail of item 3. Hence the two differences on the
   propagated linear force and both radial remainder
   estimates of force (3) hold without a mass loss.

These are all seed inputs. In particular both majorants
of [scales (1),(2)](overlap_folded_scales_dec24.md) are
$C\ell^C$ before the first interval. The contractions
and their derivatives in force §§2–3 and
[iteration (1)–(5)](overlap_folded_iteration_dec24.md)
use the force estimates just checked and the unchanged
gauge flow. Locality §§2–3 applies to the centered invariant
densities of item 3. The length increases in scales §§1–3
therefore give the same child estimates and depth sums.
Use the same lengths, masks and cuts in patches (3)–(6)
and [divergence (1)](overlap_folded_divergence_dec24.md).
The term differentiating the scalar tilt now uses precisely
the massive forces included in item 4. No extra term
comes from the fixed parameter $m$. At $m=1$ the centered
families vanish.

## 2. The two integrals with an event

Take $\Psi_m$ to be the time-one map of
[vacuum §1](overlap_folded_vacuum_dec24.md) for these inputs.
Patches (6) integrated with the factor $\beta^{-1}$
gives the first line of (1), including at intermediate
times. The stationary collar and the inclusion of the
two pure events in vacuum (3) are unchanged.
With $J(1/2)$ the count of patches (2) and
$e_\beta=C\ell^C\beta^{-3-3/10^8}$, vacuum (2) and
patches (4) give, for a scalar $c_{\beta,m}$,
$$
 \begin{aligned}
 \mathbb E_{\rm g}\mathbf1_{\mathcal A}e^{W_s^{(m)}}
  &\le e^{c_{\beta,m}+V e_\beta}
       \mathbb E_{\rm g}\mathbf1_{\Psi_m^{-1}\mathcal A}
       e^{(C\ell^{24}+C\ell^C\beta^{-1/50})J(1/2)},\\
 \mathbb E_{\rm g}\mathbf1_{\mathcal G}e^{W_s^{(m)}}
  &\ge e^{c_{\beta,m}-V e_\beta}\mathbb P_{\rm g}(\mathcal G_0).
 \end{aligned}                                                       \tag{2}
$$
Cauchy–Schwarz on the first expectation and patches (2)
give a cost $e^{C_L V\beta^{-L}}$ for any fixed $L$
in addition to the square root of the indicated probability.
The doubled coefficient is still $o(\ell^{63})$.

It remains to compare to the **same mass** on both sides.
For each $0\le x\le1$,
$f_s(x)\ge\tfrac12\log x$ with the extended value at zero,
and $f_s(x)\ge\tfrac12\log s-3/8$. Hence
$$
                 p_m^{[k]}\le e^{C k\ell+F_s^{(m)}} .
$$
On $\mathcal G$ let $r$ be the coarse length of
[removal of the floor (1)](overlap_path_floor_dec20.md)
and $u=1/(8r)<s$. The count for $|D_m|$ through any $x$
is at most that for $|D|$, hence bounded by $CV(x+1/r)^4$.
On singular values through $s$ the difference of $f_s$
from the half logarithm floored at $u$ is at most
$\tfrac14\log(2s^2/u^2)$. Above $s$ it is at most
$(s/x)^6/12$ by integrating the height derivative.
Doubling from $s$ as in the scalar comparison §1 gives
$$
 \begin{aligned}
 F_s^{(m)}&\le\log C_m(u)+CV\ell s^4\quad\text{on }\mathcal G,\\
 \int_{\mathcal G}e^{F_s^{(m)}}d\mu_\beta
 &\le e^{CV\ell(s^4+r^{-4})} Z_m .
 \end{aligned}
$$
The second line uses exactly the first, integrated inequality
of floor (1), uniform on $[0,1]$. No pointwise lower bound
on a zero Pfaffian is being used. Divide the two lines
of (2). The free subtraction and $c_{\beta,m}$ cancel.
Use the pure cost $C V\ell^9\beta^{-4}$ of vacuum (3)
and $s^4\le16\beta^{-76/25}$ to obtain (1).
This step remains valid on a deletion supported on a
vacuum-null set.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
