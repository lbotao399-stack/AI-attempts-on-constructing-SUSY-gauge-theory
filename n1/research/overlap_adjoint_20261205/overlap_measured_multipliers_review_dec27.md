# Independent review of multiplier replacement at the double hit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Multipliers (1)–(3)](overlap_measured_multipliers_dec27.md)
under its cited hypotheses**, working-tree blob
**ab21819a453e1498cd014168078bfd910d1b83b1**.
I checked all 21 local pins against
[Nested](overlap_measured_nested_dec27.md)
**907afb36d315d9771b3f07f3d11f3f81864091a0**,
[RayWard](overlap_measured_rays_dec27.md)
**d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**,
[Networks](overlap_measured_networks_dec27.md)
**87fce4392b9473174e14d323c690590e144650d0**,
[Endpoint](overlap_measured_endpoints_dec27.md)
**95053738d7184cde5fc35e2dade4b754733fb6aa**
and main **d183397cc627d42af73e3311c399e582060f92a0**,
and November PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the selected massless adjoint SU(2) Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center, zero angle, positive exponent, fixed
orientation, all saturations and the one original denominator.
Fix the output level, period and label count as in Nested.

## Placing the multiplier

For one chiral coordinate $i+u$ the two assignments of
Block (2) agree after the square root. Both retain all
output lines. At the original level the same statement
follows directly from the microscopic
[paired identity (1)](overlap_division_retained_dec24.md).
The empty factor is the norm in Reading (2). Thus for
any subset of translates and a common multiplier $Y$,
$$
 \begin{aligned}
 &\left(
 \frac1{V_N\mathcal Z}
 \sum_{\substack{u\\\mathrm{translations}}}
     \int |Y|\,\|T_{i+u,t}\|\,d\mu
 \right)^2\\
 &\quad\le
 \frac4{V_N\mathcal Z}
 \sum_{\substack{u\\\mathrm{translations}}}
     \int P_t(i+u)\,d\mu
 \ \frac1{\mathcal Z}\int |Y|^2 P_t(\varnothing)\,d\mu .
 \end{aligned}
$$
Here the subset has at most $V_N$ elements. Keeping $V_N$
in the divisor is essential. The last factor is precisely
$\|Y\|_{L^2(|\rho_t|)}^2$. The inequality also holds where
the empty reading vanishes, by the pointwise paired identity.

In Odd §2 the charge-two paired factor before taking the
square root has averaged bound $C_\delta M^{-3}e^{C_\delta y^\delta}$
after undoing the one zero-length radius and
summing the $L_N^4$ residues. The radius and residue costs
fit the exponential by Step (3). This proves (1) even
when the bounded tests vary with the translate.

## Second moments

Telescope each finite product before estimating, using
the site envelopes of Nested §2. For a smaller side $b<h'$
rotate each off-grid corner independently on the complete
original history. Every cross term between distinct corners
has one unpaired adjoint. The squared bound is
$$
 C(d/(ab))^4(ab)^8=C d^4(ab)^4 .
$$
Any common birth multiplier is bounded and has the same
connector. In Gauge (2) the empty list can be used at
$s=t+1$ eventually. For a width below $h'$ one has
$h'<3y^{20}\le y^{21}$ eventually, so the stated $B=21$
suffices. The square is bounded by the first power times
the uniform envelope.

For each mixed discrepancy fix the second site in the
squared norm. For a grid pair the second occurrence adds
only polynomially many runs to Nested §4. For a ray pair
or a ray with a grid it fits RayWard §1. The second
coefficient is conjugated on the same links. On a free
stretch the complete-line functional of Reading (2)
permits Source §2 with the empty microscopic list and
norm cost fixed at $t,d$. The exceptional volumes
$C(1+y)^C a^{1/4}$ and $C(1+y)^C a^2$ are paid in
absolute value. The first yields at worst
$C(1+y)^C a^{1/8}$ after the square root. This suffices
for (2) since $y$ is affine in $\log M$.

## Fixed equation assignment

After taking the two prescribed shifts, every other
elementary source in $\nu_2$ belongs to a scalar pair.
The exterior permutation is fixed. The factor
$Y_0-Y_1$ is common to all roots, even when the two
shifted paths move. At each fixed relative offset, use
the absolute block bounds of Hits §3 on those placements
and sum them by exponential decay. The entire power
in (3) is
$$
 a^3 M^{1/2} V_N M^{-3/2}
       =\frac{d^4}{aM}=\frac{d^4}{a_0}.
$$
With $0<\delta<1/5$ the loss from (1) is absorbed by
(2). At fixed positions the remaining tree connectors
have digit places at least $h'$. The two surviving
ordered-grid connectors and the large gauge stencils
also lie on this grid by ternary alignment. The bound
on the absolute sum of weights is preserved.

I checked 512 finite weighted translation subsets,
1,364 independent sign-rotation assignments and
1,421 exact prefactor evaluations. These checks
supplement the proof. This replaces the multipliers
in $\nu_2$. It does not bound the surviving term by
itself or prove a spectral gap.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
