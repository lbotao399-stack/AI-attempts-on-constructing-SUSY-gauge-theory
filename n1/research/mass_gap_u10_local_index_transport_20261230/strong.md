# Paying the linear cost on the next fine seed list

We give the third bound of [Probability](probability.md)
under the original integrated component, marked step
and ordinary mass estimates. This refines the
[three-list count](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/136f4fa8584dda0b7340517d830e67ce3d71c95f/n1/research/post100_actual_physical_source71_20261230/B1/U10-actual-joint-current-fine-noise-output-seed-count-exponential-source-and-ordinary-probe-dec30.md).
A count alone does not imply the bound. The crucial
change is to use a field-dependent factor on the fine
list. We explain where that dependence is held fixed
under differentiation.

## 1. Place the observation

Fix a deterministic face set $H$ of polynomial size on
level $j<N$. Observe $U=V_j$ as the **fine input** to the
transition $j\to j-1$. For the lowest comparison $j=s$
take $s$ above the fixed terminal scale of integration,
so this transition still occurs. Include these draws
and all subsequent normalized draws in the history even
when the integer comparison stops at $s$. The observation
is a function of $V_j$ alone. Integrating out the added
draws has no effect on its distribution.

Use the original threshold $t=t_j$, $\beta=\beta_j$,
and the decomposition by physical fine plaquettes in
November (10.10). On a nonzero summand, a plaquette
with $r_p>t$ **must** be a listed fine seed, since
$2\delta_{\rm fine}<1$. The converse is unnecessary.
If an orientation channel relabels plaquettes, pull
them back to the same physical list before marking.
Write $S_f$ for the listed fine seeds. Set

$$
 y_p=t r_p\,1_{\{r_p>t\}}, \qquad
 b_p=\exp(c\beta y_p)-1,\qquad c>0 .
$$

Introduce distinct commuting square-zero names
$\eta_p$ for $p\in H$, independent of all old names.
For each compulsory seed component $A$ multiply its
required product in the original integration by

$$
 \prod_{p\in H\cap S_f\cap A}(1+\eta_p b_p).             \tag{23}
$$

On a physical term each such seed has exactly one
component. This is done **before** optional factors are
expanded and before integration. The sum of the
coefficients in the new names on this term is precisely
its original value times $\exp(c\beta\sum_{p\in H} y_p)$.
This follows by distributivity and disjointness, including
terms with a seed from the overlap of the two profile
supports, where $b_p=0$. We only sum coefficients on the
complete expression. Sending a square-zero name to one
is not a ring homomorphism. Terms that are zero by
prerequisites stay zero. The exact raw marginal and the
old regulator fit are unchanged.

## 2. The reserve before integration

The needed strengthening of November (10.11) is

$$
 E_A\ \ge\ u_L t^2 |A|+v\!\!\sum_{p\in A\cap S_f} y_p
                                                                  \tag{24}
$$

with $u_L,v>0$. See also
[the weighted owner bound, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source62_20261230/U10/u10-actual-clipped-strong-fine-seed-row-thermal-mark-output-absorbed-by-weighted-owner-reserve-dec30.md).
For clarity, the part of the proof needed here is just
a split of the last absorption. The fine direct term
for $r_p>t$ has at least $3 b_f t r_p/4$ before the
selector losses. The failed selectors cost at most
$C_J L^{-2} t r_p$ per such witness after summing their
counts against the witness. The large fine term in
(10.14) is again at most $C_J L^{-2}t r_p$. Take the
original large-$L$ inequalities with strict slack
and keep a fixed fraction of the remaining
$b_f t r_p$. For inputs above $t_{\rm large}$ the
remaining fraction still dominates the extra loss
$C_L t^2 r^4$ per such input because
$r^4 t/t_{\rm large}\to0$ (here $r$ is the range
parameter of that lemma). The bounded reuse by
third-range flags costs only a fixed multiple of
$t^2$ per input. Strong seeds themselves have
$t r_p\ge t^2$. The proof for the other seed types,
and the vanishing losses per seed at the end of
(10.11), is unchanged. Decrease $u_L$ as needed.
This proves (24), uniformly in the channels and hence
after their prescribed average. The argument requires
the original large-ratio and delay margins. It does
not increase $b_f$ or evaluate a new transition.

For $0<c\le v/2$, the **entire** absolute label sum at
unit radii on the required product costs at most

$$
 e^{-\beta E_A}
    \prod_{p\in H\cap S_f\cap A}(1+|b_p|)
 \le e^{-u_L\beta t^2 |A|-(v/2)\beta\sum_{p\in A\cap S_f}y_p}.
                                                               \tag{25}
$$

The same bound holds if we ask that a particular
name occur. In particular there is no factor
$e^{O(\beta t)}$ per face left over. Repeat the
annulus, cover, profile and placement costs of (11.5)
and [Components §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_components_dec24.md)
with this reduced seed rate. They cost
$O_{L,h,A}((1+b)^C+1+\log x_j)$ per seed, negligible
against $\beta t^2$. Reserve a further fixed fraction
for the final geometric sum.

## 3. Why the new labels survive the marked estimates

The factor in (23) reads just the four physical links
of a listed fine seed. They are inside its compulsory
halo, and its positive row is assigned to the same
component. A name can use any fixed incident site as
its anchor. All original masks, required factors,
and full arguments of held integrals are kept.
There is no optional marker supported on a hypothetical
seed that can disappear in a restoration.

* On an output requiring only values use (25) pointwise
  in the actual variables. Sum all assignments of new
  names with the product **before** summing the original
  majorants.
* On a regular output use the original frozen fine links
  and the held arguments of (12.6), as in
  [Components, around (3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_components_dec24.md).
  In those coordinates all links of the marked fine
  plaquette are fixed under output differentiation.
  Thus the Borel function $b_p$ is constant for this
  derivative. Any derivative falling on the old profiles
  has the same prerequisites and support bounds. The
  original held Haar marginal and chart derivatives
  are otherwise identical. No derivative of a hard
  threshold, a minimizing tag, or a repaired link is
  charged to (25).
* For a prescribed new name root the original connected
  sum at its required seed component, using
  [Regions (6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_regions_dec24.md)
  and the distinguished occurrence count in
  [Local §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_division_local_dec24.md).
  The component contains a specified incident site,
  and the complete halo covers and placement bounds
  are unchanged. For an undistinguished component
  (25) has already summed all new name choices.
  Thus at its output, including emitted scalars, the
  norm for one prescribed name is at most
  $P_j e^{-\epsilon_j\beta_j t_j^2}$. Here $P_j$ is
  an allowed scale factor and $\epsilon_j>0$ a retained
  fraction of the true seed constant. The bound uses
  the same simultaneous complete component estimates
  for the old mass names as in the three-list result.
  In particular the old-only sector has not changed.

The new names are neutral. Extract the short regular
scalar at identity with the original marked convention.
This gives precisely increments and emitted scalars
of the class in [Local §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_division_local_dec24.md).
At birth the incident hit of all the new names together
is bounded even by their total
$T_j=|H|P_j e^{-\epsilon_j\beta_j t_j^2}$.
The schedule condition used here is that this is
smaller than the allowed hit threshold throughout the
remaining evolution. For fixed stage data and polynomial
$|H|$ it beats every fixed inverse power of $x_j$.

## 4. Normalization

Use the original ordinary compensated disk at
$z_+=z_-=\kappa_{\rm probe}/\beta_N$ from
[the signed estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source64_20261230/U13/U10-actual-primary-signed-two-mass-family-polydisk-and-quadratic-scalar-source-binding-dec30.md)
and [its fixed evaluation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_d01_vanishing_sea_mass_20261229/analytic.md).
The old fit, regular arrays and old-only scalar are
identical. At each remaining late level (2) of Local
contracts the sum containing any prescribed new name
by a factor at most $\alpha<1$ with the selected delay
and ratios. The bound includes the newly emitted scalar terms.
Write $U_{k,p}$ for the retained cost on the $k$-th
subsequent input with name $p$ and $S_{k,p}$ for the
scalar cost emitted on that step with this name.
Scalars already emitted factor out. Then
$U_{k+1,p}+S_{k,p}\le\alpha U_{k,p}$. Summing gives
$\sum_p (U_{n,p}+\sum_{k<n} S_{k,p})\le T_j$, as in
[the finite calculation](TransportEmission.lean).
Every nonempty set of new names is counted at least once.
The sum over $H$ occurs once. The small-hit check for
later inputs follows by the same decreasing bound,
using the original slack in the mass-name estimate.

At the fixed terminal scale and period use the fixed
absolute evaluation on the slightly enlarged mass-name
norm. The absolute numerator after removing the common
old-only scalar is at most $C_{d,s_0}\exp(C_{d,s_0} T_j)$.
The compensated ordinary denominator is bounded below
by the same positive constant as without new names
(one can use $3/4$ on the stated disk). This is a
division of **complete** quantities. No component-wise
positivity is assumed. Consequently

$$
 \mathbb E_N\exp\!\left(c\beta_j t_j
               \sum_{p\in H,r_p>t_j}r_p\right)
 \le C'_{d,s_0}\exp(C_{d,s_0}T_j).                         \tag{26}
$$

This is sufficient for the third line of the local
test. Use $K_j\ge72/(5c)$ and the schedule margin in
[the comparison](application.md). At changes of the
stationary parameters all constants in (24)–(26) refer
to that actual transition. Uniform versions of the
original estimates, the small-hit property, and the
clipping margin with these constants are required.

This derivation uses the integrated unmarked and
marked primitives with the same scope as the three-list
argument. It does not establish those primitives from
the finite gauge integral in Lean. The multiplier in (23) is one on every unseeded weak row.
