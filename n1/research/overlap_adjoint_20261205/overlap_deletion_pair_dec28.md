# The closed reading of the induced marked pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Tree §§1–4](overlap_deletion_tree_dec28.md)
  **44dc7d9495461c004df368a0f6532156cfef6f10**.
* [Paths §§1–4](overlap_deletion_paths_dec28.md)
  **3308648c375533967c902e642faf16c92fb9cc40**.
* [Wave §§1–3](overlap_deletion_wave_dec28.md)
  **fd21d7e773e1489b33df07043e00ae9acc23fa50**.
* [Rectangular (2)–(8)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Mixed (1)–(5)](overlap_occupied_mixed_dec24.md)
  **0acf56e684731b3bb5b6cabfb00e02c4c1bd8326**.
* [Stationary §§2–4](overlap_occupied_stationary_dec24.md)
  **be6db9289afcec35ad04616a858153b785a437dd**.
* [Pole §§1–3](overlap_window_pole_dec25.md)
  **4aeccfbd196154aa6a6885ee2e334b5fca5e0674**.
* [Loop (1)–(2)](overlap_window_loop_dec25.md)
  **adfd5193f2963937adb8c996f1ea587c3362ee59**.
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Spin history (6)–(7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Jets §§1–4](overlap_regulator_jets_dec27.md)
  **2e87e557dde4e78770cd8285c1c4b6620f25e8f2**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.


## 1. The one-loop operation

Use the unmarked history and bounds of Wave §1.
Fix an interval $[l,r]$ of constant index $J$, ratio
$L=L(J)$ and slot weight. Allow $r$ to be the bare end.
In this note the coefficients are on the cover, in
ordinary link and exterior coordinates. Continue
the tree $G_s$ of Tree (1)–(2) from $r$, or start
there with the local clover and its spin factors.
It has unit curl coefficient. Write $B$ for the
external coarse potential, $a$ for the fine slice
potential and $V(B)$ for the stationary point.
Use left increments centered there. Let
$$
                         F(a,B)=L^{1/2}S(a)G_{s+1}(a)
$$
with the arguments of $a$ understood in the chart
being used. This is an adjoint insertion at the
coarse root with the indicated exterior spin
indices on the **test**, and no excitation slots.
In particular $F(V(B),B)=G_s(B)$ through third
degree. It is invariant under the internal gauge
group fixing the roots.

Keep one covariance at fixed $B$ before extracting
the constant and linear terms in $B$. For the
notation below $Z$ is Gaussian with inverse
classical slice Hessian at $V(B)$ as covariance.
A subscript $[i]$ means homogeneous term of degree
$i$ in the left fine increments alone, evaluated
on $Z$. Let $S_{\rm cl}$ be the positive classical
action including the penalty. Let $W$ be the
unscaled log of the gauge density (including
Haar in these coordinates) and the scalar and
displacement of Integrand (1), at zero wave, after
removing the negative classical exponent. Include
the prescribed stationary scalar rows and gauge
loop and exclude residual interactions. Terms
depending only on the output have zero fine
derivative. Define
$$
   Q_s^{\,G}=\left[
        \mathbb E F_{[2]}
        +\mathbb E\!\left\{ F_{[1]}
                  \left(W_{[1]}-(S_{\rm cl})_{[3]}\right)\right\}
                     \right]_{\deg B\le1}.                         \tag{1}
$$
In the second term the expectation is of the
product. It has only zero and two excitation
slots. The pair uses the marked coefficient
first, followed by the displacement difference
in its ordered particle and hole slots.

Indeed multiply fluctuations by $\epsilon$ and
the classical action by $\epsilon^{-2}$. The
linear coefficient of the residual exponential
after factoring the stationary value is
$W_{[1]}-(S_{\rm cl})_{[3]}$. Its Gaussian mean
is zero. The degree-two term of that exponential
multiplies the same $F(V(B),B)$ in the numerator
as in the product of means. It cancels. This
gives (1) for the derivative of the logarithm
in one even insertion variable of square zero.
It also explains why the covariance of the two
linear changes must be kept even at $B=0$.
Averaging the stationary value against an
uncorrected density instead would omit that term.

Here and below one may realize the formal
calculation first at finite volume with identical
rooted trees and on a small neighborhood of zero.
Use a smooth localization equal to one near the
stationary point. Two such localizations have
identical coefficients, by Gaussian scaling and
the positive slice Hessian. The coefficients of
the quotient are independent of all the tree
choices. In fact a change of slice is the finite
gauge change given by multiplying along the
trees, with the gauge at each root fixed. Haar
integration of the internal gauges is normalized,
the density is invariant with its coordinate
Jacobian and both test and outgoing slots are
unchanged. Equivalently the integrals near the
unique stationary orbit agree after this change
and removal of the cutoff away from that orbit,
to every fixed Taylor order. This reasoning uses
only the local nondegenerate germ. The coefficient
of $B$ in (1) uses through the cubic jet of $F$,
the first background derivative of the inverse
Hessian, the fourth classical derivative and the
second unscaled derivatives. The stationary
point in these last terms needs just its linear
change. Thus the same conclusion holds for
covariant representatives agreeing through these
orders, by differentiating the finite identities.
No global stationary formula for the physical
integral is needed.

The absolute sums at a given mark of these two
tensors with an exponential in the total
displacement are bounded by $C'_J$ at some
positive rate. For $\mathbb E F_{[2]}$ use the
bounded slice covariance and its derivative,
the latter a product of two inverses and one
differentiated Hessian with a minus sign. For
the product in (1) a contraction from $F_{[1]}$
fixes one argument at the other vertex. Sum the
remaining two arguments of the cubic with their
contraction. There is no unanchored trace sum.
All these factors have the exponential bounds of
Stationary §§2–4, Stationary history and Tree,
using November Theorems 8.1 and 9.1 for the
classical derivatives. The fixed powers of length
and one further background derivative fit a
smaller rate. The centered phase and winding
rule is the one of Spin history. The finite-to-cover
error for these rooted kernels is bounded by
$C'_J e^{-c'_J n_s}$ by the same sums and
the period comparison of Stationary history,
since a mismatched lift must reach a face with
total length at least a fixed multiple of $n_s$.

## 2. The reading that includes the pair

For a local insertion $H$ with zero and two
excitation slots through linear order in the
background, evaluate on the stationary ket
with the filled-plus bra, dividing by its
empty reading. Use the scalar part and the
ordered contraction of the pair, with its
projectors and the change of occupied graph,
before differentiating. Let $\mathcal R_s(H)$
be the coefficient of the unit curl on the
result at level $s$. This is defined by first
taking the auxiliary period limit on background
waves, then differentiating at zero momentum.
For no slots it agrees with Tree §2. We verify
that it is a bounded linear functional in the
exponential norms, with just a fixed number of
position moments sufficient.

At nonzero allowed free momenta apply Pole (2)
and the anticommutator calculation of Pole §3.
The flat pair has only a regular term and one
free propagator between regular ends. A first
background variation inserts either a smooth
vertex or a product of two such propagators,
at momenta $k,k+p$ for an external wave $p$.
This follows also by differentiating the
annihilator equation $M K=N$. All regular
entries and first momentum derivatives are
bounded by the cited Taylor norms. Thus the
most singular differentiated term in the
integral for the linear response is bounded by
a fixed constant times
$$
       (1+|k|^{-2})(1+|k+p|^{-1})
       +(1+|k|^{-1})(1+|k+p|^{-2}),                               \tag{2}
$$
using centered distances to zero in the zone.
Young's product inequality bounds the singular
product by a sum of inverse third powers.
A ball of radius $d\le1$ about either pole
therefore costs $C'_J d$, uniformly when they
approach each other. For instance for a ball
not centered at the singularity use the ball
of three times the radius there if the distance
of the centers is at most $2d$, and the
supremum $d^{-3}$ otherwise. The nondifferentiated
integrals have the analogous bound with inverse
squares. The latter bound holds also on the
auxiliary mesh by the shell count of Pole §3
since $p$ is periodic and both spin momenta
are antiperiodic. This proves passage to the
period limit. Translation of the integrable
singularity in the continuum integral is
differentiable in this integral. To verify it cut the
propagators off at distance $d$ with gradient
$C/d$ in the annuli, where the same estimate
(2) applies. Both integrals and derivatives
converge uniformly as $d$ decreases. This
proves the asserted first differentiability.

The same estimates apply to the Hessian of
the logarithm of the empty coefficient of
the fine stationary ket. To see this without
choosing logarithm branches away from identity,
differentiate the stationary wedge at one
link. The occupied-line change is a regular
scalar plus an ordered pair on that wedge,
by differentiating each occupied column and
splitting it into the occupied and complementary
spaces. The occupied trace uses the regular
graph normalization, bounded by Stationary
§§2–4, with the paired orientation. More
explicitly use the graph over the free plane
on a small neighborhood, with orthogonal
projection onto that plane invertible there.
The overlap of the normalized reference wedge
with the free one is the positive square root
of the Gram determinant on the free plane.
Its log derivatives are traces of regular
kernels at a fixed varied link. The displaced
wedge adds the corresponding change of columns
and its ordinary determinant derivative. A
complementary column replaces one occupied
slot by a creation and a removal, with the
inverse occupied coordinate matrix on the
removed slot. Thus its normalized empty
derivative is precisely a sum of the pair
readings just bounded. A further derivative
has (2) as bound after one momentum derivative.
This argument takes only derivatives at identity.


Let $\mathcal T_s^G$ take the two displayed jets
of $H$ to the corresponding jets after stationary
substitution with the factor $L^{1/2} S$ on the
passive index. Apply Rectangular (7) on the same
ket, keeping both the internal contraction and the
two-open output. Then
$$
       \mathcal R_s(\mathcal T_s^G H)=\mathcal R_{s+1}(H),
       \qquad \mathcal R_s(Q_s^{\,G})=b_{F,s}.                    \tag{3}
$$
For the first identity, at fixed links on the
stationary graph the centered substitution
preserves the empty bra for the original ket
and for the ket with the insertion. Thus the
ratio at the coarse end equals the incoming
ratio with $L^{1/2} S$ applied. The stationary
graphs agree to the required degree. This
works as a finite Taylor identity including
the signed wrap. In taking the cover limit,
an exponentially small winding error times
any fixed power of the mesh side tends to
zero. Such powers suffice for the inverse
on a flat mesh by Pole (3). In the linear
response the flat adjoint entry is zero by
color and a gradient is killed by gauge
covariance. The alias zeros and the factor
$L^{-2}$ on the coarse affine test in Tree
§2 now give the first identity. The preceding
differentiability replaces any exponential
locality assertion for the closed pair.

For the second identity perform the same
finite calculation before the stationary
integration, using the empty bra after the
integration. The term from the unmarked
correction times $F(V(B),B)$ cancels in the
quotient because this is an ordinary
multiplicative insertion. In detail, if the
zeroth ket is $v$ and its first correction
is $\delta v$, the marked ket at that order
is
$$
      F(V(B),B)\,\delta v+ E_H(Q_s^{\,G})\,v ,
$$
where $E_H$ is evaluation in the outgoing
projection of Integrand (1). Thus (1) evaluated
as in §2 is the one-loop correction to the
ordinary ratio with fine empty weight. At each
fixed link that weight is the empty coefficient
of the **fine** ket by Rectangular (2), independent
of the column. Consequently the only term of
(1) besides the curvature Hessian average
of Paths §1 is a first derivative on a shift
of the stationary mean. Paths §2 proves its
zero reading for the classical and regular
scalar terms. For the empty coefficient the
shift is the inverse slice Hessian applied to
the fine gradient of its logarithm. This
gradient is zero at flat links by color.
It transforms covariantly under coarse gauges
extended over the rooted trees, since the
empty bra is invariant. The linearized shift
therefore kills coarse gradients. Its cell
symbol is differentiable at zero by (2) and
the regular stationary and slice estimates.

In particular a constant coarse potential
is killed too, by taking the limit along
each gradient wave. On an affine curl only
the derivative of that symbol can remain,
a period-$L$ array in the fine links.
Equation (2) of Paths annihilates that
array. Equivalently, in the external
differentiation the constant symbol of the
shift is zero and the cell average of the
linear marked convolution on any constant
cell wave is zero. No derivative of order
two in the soft momentum has been used.
This proves (3), including the effect of
the induced open pair on **all** later
empty contractions.

## 3. Bounded recursion for the comparisons

Start $H_r=0$ on this interval. In
the following equation $G_s$ on the right
in the subtraction is taken through first
degree only. Put
$$
 H_s=\mathcal T_s^G H_{s+1}
           +\frac{Q_s^{\,G}-b_{F,s}G_s}{\beta_{s+1}} .
                                                                    \tag{4}
$$
Then
$$
          \mathcal R_s(H_s)=0,\qquad
                   \|H_s\|_c\le C'_J/x_s.                         \tag{5}
$$
Here the norm is a rooted absolute kernel sum
with two position moments and a positive
exponential rate as in Jets §1, allowing
different rates on successive rows. The
first assertion follows from (3). For the
second take the pair at degree zero first.
The passive weights sum to $L^2$ and both
open ends have sums at most $C_J L^{-3/2}$
in the lifted outputs, so the factor is
$C_J/L$. The shift of the passive root is
at most $2(J-1)$ in coarse units. The
old lengths enter divided by $L$ with a
fixed enlargement and each new length
uses the pre-ratio end estimate in Spin
history (7). Thus (1) and geometric
summation give $C'_J/x_s$ for this row.

For the linear pair subtract an endpoint
transport completion of the flat one as
in Stationary §3. Include the new projections
or work with the projected kernels in the
ambient slots. The mismatch kills gradients.
The inherited part uses both open ends and
one curl of order $L^{-2}$, giving
$C_J L^{-3}$ in based circulation coordinates.
The derivatives of paths, end maps and
projection changes on the already bounded
flat pair are bounded by $C'_J/x_s$ at a
smaller rate by Stationary history §§2–3.
To separate the two parts carry the inherited
plaquettes directly and convert the newly
generated difference by axial paths only
once per forcing, as in Stationary §3. This
proves the bound on the second row.

The scalar part has zero flat value by color.
Its direct linear curl coefficient is the
negative of the reading of the two rows
already bounded by (3)–(5), hence has modulus
at most $C'_J/x_s$ by §2. Subtract it times
the local linear clover. For the remaining
zero-reading part use Taylor of the linear
stationary lift through affine potentials
as in Tree §2. The factor is $C_J/L$ with
two position moments, uniformly as the rate
is decreased. Indeed at distance $d\le L$ the cost
before the input weight is $C_J d^2/L$
and at $d>L$ use the undifferenced bound
$C_J L(1+d/L)^2$. New displacements use
the pre-ratio exponential estimate. The
contraction of the pair and the clover
restorations are forcing terms of cost
$C'_J/x_s$ at a smaller rate. All three
diagonal factors can be made less than
$1/2$ before fixing the forcing constants.
Use $x_{s+1}\ge x_s$ in each geometric
sum. This proves (5).

The two-slot part of $H_s$ need not vanish
at identity. In a norm divided by the weak
radius $t_s$, its weighted size can be
$C'_J/(x_s t_s)$. Dropping it as an error
of this size at every step would not give
a summable bound. In (4) the direct scalar
is allowed to compensate precisely its
closed reading.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
