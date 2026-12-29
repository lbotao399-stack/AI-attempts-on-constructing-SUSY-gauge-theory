# One link with all predictor branches present

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

## 1. The law and the difficulty

Use the original fitted massless adjoint SU(2) Majorana
half-overlap of [Variation §1](../overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md),
at fixed period $d$ and fixed sufficiently late retained level
$t$. Keep the periodic links, spin antiperiodic on the four
axes, the fixed orientation, positive exponent, smooth collar,
zero angle, trivial imposed center and every saturation. Write
$$
 a=a_N,\qquad y=x_N,\qquad S_N=\exp((\log\log y)^2),\qquad
 d\rho_{I,t}=\mathcal Z^{-1}T_{I,t}\,d\mu .
$$
Here $I$ is a bounded list of microscopic centered coordinates.
Use the common gauge history through $t$, the full exterior
coefficient at $t$ in Hilbert norm and one original signed
vacuum division. An output can still be tested by the draws
from $t$ through zero. We assume the hypotheses of the cited
estimates, including the selections of Variation and
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**. In particular
keep the shared substitutions of Proposition 118.6 and
Lemma 118.7, pp. 954–955.

We will need one weak derivative in the long product
replacement of [Passage (1)](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md).
Variation of a measure does not control variation of its
derivative. For instance the positive densities
$1+n^{-1}\sin(n\theta)$ on a circle converge in that norm
to the uniform density. Their derivatives have a constant
nonzero norm. The discarded part in Passage (5) needs a
new estimate. We give it using **one extra fine bond** $e$.
On this bond we allow every failure of the first block
algorithm, including changes of the sets eligible for sampling.

Use the delay convention of Variation §2 and
[Step (3)–(4)](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
When fixing the sequence include the finite constants for
the local one-bond calculations below, for both possible
neighboring steps. We use $C_j\le y^{1/8}$ eventually for
their combined cost in an exponent at first index $j=J_N$.
This is a fixed-ratio requirement imposed before taking the
limits. It is sufficient to include the number of branches,
their one-dimensional partition bounds, first window sizes
and the fixed-ratio constants already used in Passage.
There is no new gauge kernel or refitting for the observation.

## 2. Bounded variation of the local likelihood

Hold the first output and later arguments fixed. Keep the
tree tags, all repair data of the output and the admissible
reference choices as in
[Conditional §1](../overlap_adjoint_20261205/overlap_division_conditional_dec25.md).
Move $V_e$ on a full left circle $\exp(i\theta\sigma)V_e$
with $\sigma$ a unit Pauli direction. Give the parameter
probability Lebesgue measure on $[0,2\pi]$. Put the original
six incident bare face weights in $p(\theta)$. They include
the collar. Temporarily separate out the following first
step variables.

* Collect the site-choice tags whose frame tests or formulas
  can use the bond. Include all bond-choice tags incident
  to these sites and those using the bond in their own
  frame-to-frame samples. Use all possible dependences.
* Put every likelihood for these choices and the conditional
  noise densities of those output bonds in $L_\alpha(\theta)$.
  Here $\alpha$ records their tags, with the original product
  reference probabilities $\pi_\alpha$. Keep the values of
  neighboring unaffected frames fixed. Include each likelihood
  exactly once, even when a frame supplies several transports.

All other choice and noise factors are independent of
$\theta,\alpha$. In particular if a site tag is in the list,
no incident noise factor is outside it. The raw first tree of
[Integrand §1](../overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md)
and [Moving §1](../overlap_adjoint_20261205/overlap_division_moving_dec24.md)
is essential. At the fixed later fields and fixed trees,
the ket uses the smoothly clipped raw links and the fixed
repaired output in
[Repair (1)](../overlap_adjoint_20261205/overlap_occupied_repair_dec24.md).
It does not use $\alpha$. In particular we do not freeze an
input repair or a minimizing branch as a function of the
varied bond. Any unused input repair can be integrated out.
The output column of Variation (7) keeps its full dependence
on the varied raw link.

For all fixed remaining arguments we have, with $\operatorname{Var}$
the one-dimensional variation including possible jumps,
$$
 \max_\alpha\left(\sup |L_\alpha|+\operatorname{Var} L_\alpha\right)
     \le \exp(C_j y),\qquad
 \sum_\alpha\pi_\alpha L_\alpha(\theta)\ge\exp(-C_j y).             \tag{1}
$$
The lower bound is **only for the average over the local tags**.
Some particular choices may have probability zero.

Here is a proof of (1). Use November §7.1, pp. 36–38,
including the actual eligibility inequality on p. 37,
and the uniqueness assertions of §8.7.2. At fixed ratio,
all frame and predictor tests, their possible samples and
the scores $s(U_b Q_b^{-1})$ are semialgebraic functions
of the local data. In fact SU(2) is a real unit sphere in
four coordinates. Products and inversion on it are polynomial.
The chord uses the nonnegative square root. The axial
inequality and choice among finitely many alternatives use
these same operations. The graph of a minimizing frame is
described by membership in a finite product of these spheres,
the root equality and comparison of its score with **every**
other frame. Quantifier elimination over the real closed
field gives a semialgebraic graph, single valued where used.
Use the same argument for the bond minimizer, restricting
to its specified branch. The remaining tag probabilities
are constants on the finite choices of eligible sets. This
description includes the actual strict and weak inequalities.

Cover the motion circle by finitely many ordered rational
arcs, using the half-angle rational parametrization and its
translates. Semialgebraic cell decomposition and monotonicity
in one variable give a **uniform finite** partition bound at
this ratio. More explicitly, partition over the remaining
arguments with the moving scalar last. Include discontinuities,
ends of the tags' eligibility sets, and ends of the intervals
of increase, decrease or constancy of the sum of affected
noise scores. Monotonicity on an interval can itself be tested
by quantifying over two scalar arguments. One can equivalently
use a differentiable cell decomposition, then separate the
signs of the scalar derivative. The number of cells bounds
the number of intervals and isolated points in each fiber,
including ties. The fitted inverse coupling is independent
of this partition.

On every open interval the tag likelihood is constant and
the noise exponential monotone. For $0\le s\le2$ each normalized
noise density is between $\exp(-2\kappa\beta_N)$ and
$\exp(2\kappa\beta_N)$, where $\kappa$ here is the block
stiffness. The number of affected bonds and the upper bounds
on reference likelihoods are finite at this ratio, and
$\beta_N\le C y$. On monotone pieces bound variation by
the oscillation and charge at most twice the supremum for
each endpoint jump. This proves the first bound of (1).
For the second bound sum the normalized tag probabilities
at each $\theta$, first over the affected bond tags at their
actual site outcomes, then over those site choices. Their
total is one. Use the lower bound on every noise factor.
No partition of the physical law by independent copies of
a shared predictor has occurred.

## 3. A reserve estimate on the failed part

Suppose $0\le B\le1$ is supported on a union of at most
$C(C'_j)^R$ intersections of $R=\lceil y^{3/2}\rceil$
of the separated event probes of
[Source §2](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md)
and [Passage (2)](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md).
Use $H=\lceil y^4\rceil$ there. Take the probes and
the factors determining $B$ outside the varying bond's
first-step windows, with the stated separations from
$e$ and $I$ for the probes. $B$ must be independent of
$\theta,\alpha$. We use just $C'_j$ of the event witnesses
in Passage, with $\log C'_j=o(S_N^{3/2})$.

Let $g$ be a product using $e$ once, with all remaining
arguments $D$ independent of that link when first output,
tags and later variables are held fixed, as in Passage.
$D$ may include $\alpha$. A derivative in a left or right
unit direction of $g$ applied to any smooth bounded test
$Y(g,D)$ has the estimate
$$
 \left\|\int B\, (\mathcal X_g Y)(g,D)\,d\rho_{I,t}\right\|
          \le C_{t,d,I,P} a^P\|Y\|_\infty\qquad(P>0).              \tag{2}
$$
A bounded coefficient functional on the whole output
is also allowed as the value of $Y$. Test first with
bounded first derivatives and Borel dependence on $D$.

Indeed move the derivative to $V_e$. The prefix and suffix
are independent of $V_e$, including in a reversed traversal.
Use the corresponding left or right invariant direction,
with sign minus on inversion. One may use a constant
direction for a left action on $V_e$ or for a right action
on it, depending on the requested side and the traversal.
Both circle arguments in §2 apply. Insert an independent
uniform angle by Haar invariance, with all other variables
fixed. In bounding the differentiated distribution, integrate
by parts around this circle with the **entire** coefficient
$L_\alpha(\theta) F(\theta)$, where
$F=p T_{I,t}$. The remaining weights, $B$ and the vacuum
division are outside this operation. Use the periodic
bounded-variation derivative, which includes the jump
at the cut. It suffices by (1) to pay
$$
    e^{C_j y}\int\big(\|F\|+\|F'\|\big)\,d\theta/(2\pi)
$$
with a larger constant. In fact $\sup\|F\|$ is bounded
by its mean plus the integral of $\|F'\|$ with ordinary
length measure. The product variation is bounded by the
sum of $\sup |L_\alpha|$ times the variation of $F$ and
$\sup\|F\|$ times the variation of $L_\alpha$.
[PathVariation.lean](PathVariation.lean) gives the
finite-partition inequality, including arbitrary base
point and jump costs. [CircleSum.lean](CircleSum.lean)
keeps the two traces in the summation by parts and proves
the periodic estimate with this cost.

The supported product in $F$ extends smoothly by zero
in the integration argument of
[Weak graph §1](../overlap_adjoint_20261205/overlap_variation_graph_dec27.md).
For the derivative on an incident bare face use
[Collar (2)–(4)](../overlap_adjoint_20261205/overlap_variation_collar_dec27.md).
The bounded multiplier costs $C_d a^{-17}$. The discarded
absolute cost stays below $\exp(-c a^{-8})$ even after
$e^{C_j y}$. Indeed restore the noise comparison of (1)
first. Removing one face in the remainder uses the same
unnormalized integral as Collar (4), with the same volume
cost $O_d(a^{-4}\log(1/a))$ in the exponent. At fixed $t$
one can also expand all output coordinates for this
remainder, using the contraction bounds on the columns
and the finite exterior order at $t$. No inverse of a
sector Pfaffian is used.

In all other terms the full bare weights are present.
The bound after taking the variation no longer depends on
$\alpha$. Restore the tag and noise average under the
integral using the second inequality of (1), as in
[TagRestore.lean](TagRestore.lean), at cost
$e^{C_j y}$. Haar invariance then undoes the auxiliary
angular integration. For the derivative on $T_{I,t}$
use Passage (2) with $k=1$, and otherwise with $k=0$,
in both cases $q=R$. The direction may be expanded in
the three unit directions at norm cost at most three.
Discarding the event restriction only on the tiny
collar remainder, the total bound for unit tests is
$$
 C_{t,d,I} (1+a^{-17})y^{C_I}
     \exp\big(C_j y+R\log C'_j-R S_N^{3/2}/2\big)
       +C_{t,d,I}e^{-c a^{-8}} .                                  \tag{3}
$$
Since $\log(1/a)=O_d(y)$ this proves (2).
There is no appeal to differentiability of an event
indicator on the varied link.

The weak derivative used in (2) is a countably additive
coefficient measure. For example, for each fixed complement
push the circle derivative of the bounded-variation vector
forward to the full product, retaining that complement.
Its values against continuous circle tests are measurable
by the integration by parts formula and approximation by
smooth tests. Extend to Borel tests by the monotone class
argument in each component. The integrable variation
envelope above permits integration over the complements
and tags. Equivalently one may start with countably many
continuous tests dense in the circle's unit ball to measure
the variation. The maps and finite-dimensional spaces at
every cutoff here are Borel. This construction supplies the
bound on arbitrary bounded Borel tests after transposition.
