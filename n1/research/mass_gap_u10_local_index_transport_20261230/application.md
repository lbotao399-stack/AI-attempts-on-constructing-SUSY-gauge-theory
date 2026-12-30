# The comparison on all levels of one history

Take the original periodic $SU(2)$ gauge boxes and the
antiperiodic spin line on all four axes, trivial imposed
center and angle zero. Use the real positive probe
law of [the one-mass test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/README.md)
at fixed physical period $d$. Keep the original
tuned arrays and the whole normalized chronological
history. No mass or action is fitted to a particular
history. This part of the argument is deterministic
on an event. See [probability](probability.md) for
the cost of that event.

## 1. What is compared

At level $j$ let $a_j$ be the physical mesh, $n_j=d/a_j$,
$\beta_j$ the actual running inverse coupling, $t_j$
the actual direct threshold, and
$S_j=\exp((\log\log x_j)^2)$ with $x_j$ as in
[the increasing schedule, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md).
Use the true fine-to-coarse ratios $L_j=a_{j-1}/a_j$
and the actual tensor and selector data at each end.
Assume $t_j\asymp S_j/\sqrt{\beta_j}$,
$\beta_j\asymp x_j$ in the following explicit example
of margins. Alternatively insert the actual $t_j$
in the tests below. [Schedule](schedule.md) checks
the scale inequalities for the delayed trajectory.

Choose the comparison lengths

$$
 R_j=t_j^{-1/2} S_j^{1/8},\qquad w_j=a_j R_j .
$$

Here $R_j$ is in sites and $w_j$ in physical length.
For an adjacent comparison use the **same physical
length** $w=\max(w_j,w_{j-1})$ on both sides.
Let $\widehat R_j$ bound the sizes in sites of all
the lengths used at $j$, namely the maximum of
$w_k/a_j$ for $k=j$ and its neighbors in the history.
Use a fixed constant multiple, say side $100\widehat R_j$,
for the input cubes centered at lattice sites. This
covers every required patch and endpoint offset once
the fixed stencil margins fit. The amplitude conditions
will hold in every such cube.

We give sufficient schedule conditions to make the
uniformities transparent. They are conditions on the
already chosen trajectory.

* $S_j\to\infty$, $S_j=x_j^{o(1)}$,
  $n_j/\widehat R_j\to\infty$ and
  $\widehat R_j\le R_j S_j^{1/16}$ eventually. Then
  $R_j^4\asymp\beta_j/S_j^{3/2}$ and
  $\widehat R_j^4=O(\beta_j/S_j^{5/4})$.
  These are local regions in the support range of
  [packet 70](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source70_20261230/README.md).
* Choose the path truncation, averaging width and
  error tolerances in [Clipping](clipping.md) for a
  fixed positive margin between $A_0$ and $A$.
  The selector radius, smoothing paths, averaging
  stencils and predictor read hulls are $o(R_j)$
  in their native units. Allow one extra fixed
  incidence buffer. The actual constants in the
  clipping errors multiplying $t_j$ or $t_j^2$
  must fit that margin. In the discarded term require
  $C_{p_0,B,j}K_j=o(S_j^{1/4})$ including all selector,
  path and incidence factors. In particular for any
  $R_j\le R'\le\widehat R_j$ the error in (1) is
  bounded by $C_{p_0,B,j}K_j/(t_j R_j^2)=o(1)$.
* For the preliminary link movement and (14) of
  [Transports](transports.md) require the displayed
  errors to vanish with the actual constants,
  uniformly at the above lengths. For (14) take
  $h=a_j/w$, $H=a_{j-1}/w$ and
  $C_h=C_j+K_j/(t_j R_j^2)$ from the bound on the
  full chord sum in [Clipping §2](clipping.md).
  It suffices that the products of constants multiplying
  $R_j^{-1}$ are $x_j^{o(1)}$, and that the noise
  budget in (14) is fixed.

For example with fixed step data and a fixed ratio these
requirements hold sufficiently far up a constant plateau.
On an increasing schedule finite constants at each choice
of smoothing indices and ratios can be included in the
delay conditions, with both neighboring transitions
accounted for. The proof requires these margins or their
literal counterparts on the selected schedule. It does
not choose a different set of parameters after examining
a sampled field. An estimate only on the last plateau
would not establish the all-level assertion.

## 2. A deterministic event sufficient for the probe

Fix $A_0=16$ and $16<A<9\pi^2/5$. From the bare
level $N$ to a fixed sufficiently late level $s$
require the following in the indicated cubes.

1. On the admitted bare field,
   $\sum r_p^2/2\le A_0$.
2. At each strictly lower level $s\le j<N$,
   [(15)](clipping.md) holds with $A_0,K_j$ for
   its actual raw field and actual clipped rows.
3. The noise squared chord sums in (14) are at most
   the chosen constant on every step and the required
   input schedule margins hold.

For sufficiently late $s$, every such history satisfies

$$
 |\nu_N|\le 4 C_A\left(\frac{d}{w_s}\right)^4 .         \tag{20}
$$

Indeed (1) of the theorem holds on every interior
level after the preliminary change of links in
[Clipping §4](clipping.md). For the comparison of
transports, return to the raw field by (11). Compare
the raw fields by (14) at the common $w$ and undo
the preliminary change at the other end. All three
comparison errors vanish uniformly. At the bare
level use the field itself and the initial-value
part of [the theorem](statement.md).

To pass on the **same field** between the different
units needed at its two interfaces, insert a finite
sequence of lengths with successive ratios in
$[1/2,2]$ between $w_j$ and $w$. All of (1) and
the error estimates remain valid because all these
lengths are in the priced range. The comparison of
the raw transport with itself has zero cost. Use
the same physical endpoint convention throughout.
The stability theorem therefore applies first at
the common length across an interface and then
at all the intervening lengths on each fixed field.

The equalities just obtained are equalities of
integers. Uniform smallness beyond $s$ means a
single threshold works for every comparison on every
history in the event. Otherwise one could pick
failing comparisons arbitrarily far out and contradict
the sequential theorem. Neither the number of levels
nor the number of length doublings has to be bounded.
The initial value is thus the terminal comparison
integer up to the factor $\pm4$. Apply the terminal
bound of the theorem. For fixed $s,d$ the right hand
side of (20) is bounded independently of $N$.
If comparison lengths have mild cutoff dependence
one uses a fixed positive lower bound for $w_s$.

In particular no choice of an intermediate integer
has to be made by a measurable rule for the probability
argument. The event uses the stated **physical** tests
and implies a bound on the original measurable index.
There is no marking of a repaired configuration, no
charged action assigned to a filling and no identification
of the propagated occupied graph with a native Wilson
projector.
