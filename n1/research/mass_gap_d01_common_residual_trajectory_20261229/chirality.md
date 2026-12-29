# Anomaly, soft insertion and reflection on the same sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

We check the four requirements of
[AP Common §2](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md).
Locality (L) and the sources (S) are treated
in [Trajectory §§2–3](trajectory.md) and
[Continuation (3)](continuations.md).
We check the chiral statement (Q) with a residual
and the asymptotic positivity (P) here.
Finite-cutoff **exact** claims in AP Common
at zero mass retain their original domain.

## 1. The exact source identity

Let $\iota$ denote the signed excess of plus
over minus slots saturating the kernel in the
occupied convention. The index theorem used in
AP Common gives $\iota\in4\mathbb Z$ for each
admitted field in the chosen sector. Taking
the other convention for the sign of the
index changes only its name here. A nonzero
massless centered coefficient has this excess,
since off the kernel the centered contraction
pairs opposite chiralities. This holds also with
a simultaneous set of ordered slots from
different pullbacks.

For a centered monomial of excess $Q$ use
the **unscaled** polynomial on $U_A\Psi$ of
[Mixing §1](mixing.md). Its mass coefficient of
powers $p_+,p_-$ can be nonzero only if
$$
                   Q+2p_+-2p_-=\iota.                            \tag{1}
$$
Indeed expand the product on **all** pairs in
[Source §1](../mass_gap_d01_vanishing_sea_mass_20261229/source.md). A signed plus pair adds
two plus positions and a minus pair two minus
positions. Repeated coordinates are tested in
the exterior order before the pairing. For
every real $\alpha$ this gives the identity
on each admitted configuration
$$
 e^{i Q\alpha}W(e^{2i\alpha}m_+,e^{-2i\alpha}m_-)
                   = e^{i\iota\alpha} W(m_+,m_-) .                 \tag{2}
$$
This statement uses the undivided polynomial,
including all zero-mode contributions. The
identity and the multiple of four are both
needed. For instance (2) at $\pi/2$ gives
$i^Q W(-m_+,-m_-)=W(m_+,m_-)$ and in the
vacuum the sign change leaves the polynomial
unchanged. The allowed charges in $4\mathbb Z$
need not be zero. We do not assert a nonanomalous
continuous $U(1)$ symmetry. At positive real
mass the exact law need only preserve fermion
parity.

Equation (2) applies before converting a raw
source. For the conversion include the unchanged
unit exponential and the two free factors
$\sqrt{1-m_\sigma}$ on their own chiralities,
as in Mixing §1. The connected soft insertion
in the undivided centered polynomial is given
by differentiating the two mass arguments on
the left. At equal masses it is
$$
          2i m\sum_o (Z_+(o)-Z_-(o)),\qquad
          Z_\sigma(o)=\sum_{\rm colors}\sigma X_1X_2(o,\sigma).
                                                                    \tag{3}
$$
For a raw coefficient add the derivatives of
the free factors. One such derivative divided
by the factor is $-i\sigma m/(1-m)$.
One must also differentiate local subtractions,
the corrected equation and any centering mean
which depends on the mass. These are part of
the source prescription. In normalized readings
the derivative of a quotient subtracts the
vacuum multiple on the same law. In particular
the pure numerical exponent of the mass
profile cancels **as a function**, before
this differentiation. Equivalently apply
$2i(u_+\partial_{u_+}-u_-\partial_{u_-})$ at
$(1,1)$ to the complete prescribed reading,
with the other physical data held fixed.
The right side of (2) differentiates to the
index insertion, with its own vacuum subtraction
after division. These conventions retain the
anomaly. Local coincidences are not omitted
from (3).

## 2. Bounds on the explicit breaking

Here and below $E_N$ has the meaning of
Trajectory §1. The following are estimates of
the term **in the normalized identity**, not
of the unsigned number of mass occurrences
on a full torus.

* In the AP current and pair experiment with
  physical sources at the microscopic cut the
  connected operation (3), including the jets
  in [Continuation §1](continuations.md),
  costs $C_{s,d}(1+n)\rho$ on a smaller fixed
  source ball with the output retained at
  any fixed $s$. Indeed the two components
  obey the same linear estimate in Trajectory
  §2. Polarize the mass arguments of
  [Ball (1)–(4)](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md),
  summing absolute costs of both signs.
  Each added sign choice per mass occurrence
  costs at most a factor two, absorbed by
  shrinking the mass radius. The higher
  bounds and cancellation of the pure
  numbers are precisely those of Continuation
  §1. At least one mass occurs in the
  derivative and $\sup_{k\ge1}k2^{-k}\le1$.
  Use $a/b_n\le C(1+n)$ on the common
  physical disk. For the delayed AP test use
  the second estimate of Continuation §1
  with this differentiated mass increment.
  Its additional cost at the moving cut is
  bounded by $E_N$.
* For any fixed list with all its coincident
  positions on the increasing schedule use
  [Products (4)](products.md) separately on
  the two mass arguments. With the actual
  equations and breakings use [Mixing §5](mixing.md)
  as well. The bound is $E_N\rho$ including
  the derivatives of all field and numerical
  subtractions. On the measured fixed graph
  [Measurements (4)](measured.md) gives
  $C E_N\rho+C_A y^{-A}$ for any $A>0$.
  This includes the retained output and
  unconditional summation over the specified
  assignment variations. On the unfiltered
  delayed hierarchy of [Selection §1](../mass_gap_d01_vanishing_sea_mass_20261229/selection.md)
  one may first fix its delayed start, take
  the complete output at that start in
  Measurements with the microscopic physical
  list empty, and apply the actual finitely
  many ordered operators there. Their finite
  costs and the scalar correction there do
  not depend on the differentiated parameter.
  Mixed elementary contacts with the retained
  slots have already been retained. Increase
  the onsets before moving the start. This
  proves vanishing for every fixed degree on
  that hierarchy. No derivative of a sharp
  threshold is being taken.
* In the Ward reading the three forbidden
  entries obey
  $|\bar c_1|+|\bar s_2|+|\bar\tau_2|\le E_N\rho$
  at either distance. They vanish at zero
  by AP Common. Use [Ward (3)](../mass_gap_d01_vanishing_sea_mass_20261229/ward.md),
  including the whole defect and its
  central differences. The differentiated
  bounds follow in the same way by the
  signed Cauchy estimate above, with the
  two original current conversions of Ward
  §2. [Weight (1)](weight.md) gives the
  nonzero denominator and the residual on
  the entire required segment. Finally
  Trajectory §2 bounds $|\mu_j|/a_j^1$ at
  every level by $C_d(1+n)\rho$.
  The same bound with an enlarged constant
  follows after one logarithmic derivative,
  by summing $k2^{-k}$ against the absolute
  majorant on the larger radius. These
  statements concern the full local
  logarithm.

To pass the **discrete** chiral selection rule
to the complete AP norm, apply at each mass
the charge projector with coefficients
$\frac14 i^{-bQ}$, $0\le b<4$, to the four
rotated test lists. The spin phases act
isometrically on the charge basis, also
in the absolute coefficient norm. The
massless readings of every forbidden
component are zero by AP Common. Their
massive norm is therefore bounded by the
difference in Continuation (3). This
argument applies in particular with the
shared noise and the original subtraction
of the elementary contacts. For calibrated
fields and the fixed-degree enlarged
hierarchy the same conclusion follows
from Selection (1) or Measurements and
the finite triangular changes. An explicit
unit contact in a **raw** coefficient
retains its assigned rule. The selection
statement is about the centered arguments
of AP Common. This proves (Q) with its
stated residuals and the exact selection
rule in the limit.

## 3. The same reflection comparison

Take any finite list of the centered half-space
words with the specified positive physical
margin from a reflection plane
$x_\mu\in(\mathbb Z+1/2)a_0$. Use the actual
reflected tests and the same coefficient order,
in both parities. Let $G_m,G_0$ denote the
matrices of their forms at fixed period.
The entries of $G_m-G_0$ tend to zero by
Continuation (3) and, for the enlarged list,
Selection (1), with the physical test
conventions of those notes. The same
unfiltered statement follows from the
microscopic estimates of Products and
Measurements where those representatives
are used. For instance the signed mean
change of a local contracted pair is
included in the comparison. All products
are on one history through the reflection.
The matrix norms tend to zero since the
list is finite.

Use the positive comparison $G_{\rm pos}$
of (P) in AP Common at the **reference**
parameters. For every vector $z$ on this list,
$$
 \operatorname{Re} z^\dagger G_m z\ge
 -\|z\|^2\big(\|G_m-G_0\|+
                         \|G_0-G_{\rm pos}\|\big).                 \tag{4}
$$
The anti-Hermitian part has the same vanishing
bound up to a factor two. The second error
is exactly the original comparison with all
its physical rescalings. This proves
asymptotic positivity, including the
elementary fields and measured links for
the time axis in that statement. It gives
no assertion that the finite massive
overlap kernel is reflection positive.
First remove the cutoff at each selected
equal period. Then take the local
four-direction volume limit of
[AP Volume](../overlap_adjoint_20261205/overlap_antiperiodic_volume_dec25.md).
Both limits are reflection positive in
the same domains. All four spin signs are
negative and the gauge periods are positive
in this prescription. No periodic parity
trace or anisotropic thermal limit enters
the construction.

The bounds may be imposed at the same
onsets as [Trajectory](trajectory.md), with
the actual graph, class, period and order
quantifiers. The mass, not merely its
reference at zero, is the same in
(L), (S), (P), (Q) and the sharp
comparison.
