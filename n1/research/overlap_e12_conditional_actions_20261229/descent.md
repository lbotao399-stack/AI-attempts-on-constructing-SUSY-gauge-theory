# Separate action on conditional measurement classes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Ray proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/46622d59faa4cd044486d96bc945b4dd98f239e8).

## 1. Which equalities of measurements are preserved

Use [Replacement](replacement.md) with its assumptions,
coefficients and order of limits. Fix homogeneous parity,
and work degree by degree up to any fixed bound. The
following notion of equality uses actual products.

* First use a finite linear combination $U$ of the elementary
  words there with uniformly bounded data. Include the
  allowed gauge factors and bounded tests. A measured
  coefficient may be read on the graph and history jointly,
  with any of the specified individual exterior slots.
  Additional polynomial positions use the retained physical
  prescription, on every sublist. The elementary labels are
  the arguments varied here.
* Test by adjoining **any** further allowed finite list $V$,
  with any incidence, with the same choices of shared graph,
  births and output substitutions. Include the enlarged
  equation square and the full product prescription, and the
  original sign for returning to the given order. One may
  include arbitrary further physical labels as spectators
  on their respective test balls. Use the full coefficient
  variation before the final bounded reading on the allowed
  graph and history. Equivalently allow all unit bounded
  joint dual tests there. The letters of a Borel coordinate
  expansion may first be taken separately. Later use the
  absolute costs of Basic §5.
* Call $U$ null if for every such complement the readings
  $[U V]_N$ tend to zero in that variation. For a sum
  of parities require this separately on the two parts.
  This concerns differences of expressions on the same
  variables. In particular a repeated occurrence does not
  receive a new link assignment.

One version takes the cutoff limit at fixed $t,d$ with
the whole output as in Replacement. Another uses the
joint diagonal of
[Basic §2](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md)
on the physical experiment with $s<t$. In this version
include every finite degree, geometry and data bound used
in the comparison, as in §4 below. The graph may be fixed
or the common growing graph at the cutoff for the uniform
comparisons. For the domain of changing square rows the
test family includes the same changing rows with bounded
cost, in particular the deterministic cell profiles of
[Probes §2](probes.md). For the original fixed resolution
domain one may use fixed positive widths and their smooth
tests, on every fixed grid enlargement, with the indicated
completed and shrinking tree data. In this last case all
active rows have fixed positive widths before truncation.
These definitions do not use a positive conditional
probability on the signed physical law.

**Theorem.** Each of $D_H,D_Y$ of Replacement (1) carries
null expressions to null expressions, for either charge.
Thus each of the two individual renormalized operations
in its table acts on these classes. The assertion holds
also on the row and absolute completions in §4 and is
covariant under the physical changes of §5. A marked
block can be used beside arbitrary permitted complements.

Here a varied argument is a whole input of the operation,
for example a product regarded as one input. If only a
particular position in that product is to be varied, keep
that position as a separate specified input and apply the
operation there with its graded sign. The theorem imposes no
identification of different **internal** choices of marked
position after forgetting those positions. Even
$D_H(H_1H_2)$ uses two slots whereas a mark on $H_1$
alone uses one.

The null condition matters. An odd word $H_p Y$ has zero
unvaried vacuum reading. Its two marked readings need not
vanish separately, as the common six-run plateau in
[Tree §4](../overlap_adjoint_20261205/overlap_tree_compensation_dec29.md)
shows. It is the availability of complementary measurements
that allows the two actions to be separated.

## 2. The combined operation and the missing second relation

With the order and signs just specified, (2) of Replacement
implies
$$
     [(Q U)V]_N+(-1)^{|U|}[U(Q V)]_N=o_{\rm TV}(1).                \tag{1}
$$
Indeed the unvaried comparison on each substituted word
has error $O_{t,d}(y^{-1/60})$. After reordering, the
right hand comparison is the passive evaluation of
$Q(UV)$ with unchanged physical factors. This is zero
at every argument. A homogeneous physical spectator has
zero action here and its parity contributes in the usual
graded permutation. The same applies if there is an
exterior output, after fixing its parity and doing the
conversion of Basic §4. Each $Q V$ is allowed by (1)
of Replacement. It follows that $Q$ preserves nulls.

We prove that $S_c$ preserves them too for every nonzero
real $c$. For fixed $V$ write $V'=S_{1/c} V$. Then
$(S_c U)V=S_c(U V')$ exactly in the label algebra.
Choose $z$ in Probes to include the real and imaginary
clover data of every monomial of $U V'$. Use the whole
finite list at once, padding with repetitions or zero if
necessary. Its size is bounded independently of $N$ and
the same $M$ works at each $N$.

For each fixed filter degree $n_0$ compute Probes (3)–(5).
Its expansion by Probes §2 tests $U$ against actual
complements. In particular a coefficient involving two
profiles from **inside** $U$ is measured by appending two
new signed rows with those deterministic data, leaving
the original $U$ unchanged. All coefficients used in the
linear combination outside the test are bounded in $N$
at fixed $n_0,m,b,c,M$. Use one assignment of signs on
the entire finite expansion and all the finitely many
terms of $U V'$. By nullity every such reading tends to
zero. Probes §2 compares their sum with the filter
insertion, with vanishing error. Probes (6) and the
last paragraph of that note therefore give
$$
     \limsup_N \|[(S_c U)V]_N\|_{\rm TV}
                  \ \le\ C_{U,V,c}\frac{M}{n_0+1}.                 \tag{2}
$$
The constant here is independent of $n_0$. All terms
on the error side of the implementation at fixed $n_0$
have already vanished. Let $n_0$ tend to infinity.
If there are no clovers in the input, scaling it is the
identity. For the fixed resolution domain use instead
the observed, bounded entries in Probes §2 in the same
argument. The discrete quadratures can equally be replaced
there by their limits to vanishing error, since at fixed
filter degree there are only finitely many such changes.
No division by an unmarked mean is involved.

## 3. Separation

Both $S_2$ and $S_{1/2}$ preserve nulls, so the same is
true of $P=S_2 Q S_{1/2}$. By Replacement (3),
$$
             \kappa D_H=(4Q-2P)/3,\qquad
                        D_Y=(2P-Q)/3.                              \tag{3}
$$
This is an equality of label operators. Use $\kappa>0$
and then the bounded fitted multipliers of the table.
The actual operations on two representatives have the
same weak readings by the error bounds of Replacement.
In particular these actions are simultaneously determined
on the same conditional class. This proof would fail if
one used (1) alone. See
[ConditionalSplit.lean](ConditionalSplit.lean) for the
subspace calculation.

For example, on the elementary algebra the graded
commutator of two such $Q$'s annihilates clovers and
equations and every inactive letter. On a six-run
ordinary it is
$\kappa(D_{H,f}D_{Y,g}+D_{H,g}D_{Y,f})Y$, using the
specified spin maps for the two tests. This follows on
generators and then by the graded Leibniz rule. Its value
is an equation substitution on that same row. This is
a statement about compositions of the limiting label
operators. It does not identify a two-current collision
of bare insertions with this commutator.

## 4. Completions and limit order

For a deterministic completed row use all available terms
at each cutoff. Truncating a tree or extra row costs a
constant times its omitted square norm, including the
second budget for a noisy row. For bounded Borel coordinate
expansions use the absolute norm of Basic §5. Both follow
from the uniform comparisons of Replacement applied
multilinearly. The same estimates hold with any one
slot acted on by (1) there, since the charge profile is
bounded and the extra rows retain their prescribed paths.
For joint smooth tests use the separated profile expansion
of [Measured §1](../overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md)
with the required finite increase of test order. On
$q$ continuous measured variables with separate order $m$,
decay of order $(m+4)q+2$ leaves summable Fourier tails in
$4q$ dimensions, after the required physical derivatives.
Thus it suffices to handle absolutely convergent sums of
products with fixed bounds on degree and fixed data classes.
Here that means convergence with the sum of products of
the row costs, test seminorms and coefficient bounds, or
the corresponding uniform tail estimates on those balls.

There is a point about nullity of a completed expression.
Its truncations need not themselves be null. For fixed
$V$ and $c$, first reduce $V$ to a finite list by
continuity of the conclusion. Choose a finite part $U_0$
with omitted norm at most $\epsilon$. Put the clovers of
$U_0 V'$ in the filter. In the comparison for the
**whole** $U V'$ the difference between the scaled
reading and the filter reading is at most
$$
              C_{U_0,V,c} M/(n_0+1)+ C_{V,c}\epsilon              \tag{4}
$$
after taking upper limits. On the finite part this is
Probes (6). On every omitted term use (7) there, which
holds on any larger list, and the original scaled bound.
The second constant is independent of the chosen part
and filter. For a truncated row inside a monomial
telescope in its arguments. The same bound applies.

To see that the filter reading on $U V'$ vanishes,
**fix the filter first**. In the signed implementation
of §2 include a still larger finite portion of $U$
when choosing the deterministic signs. The finite expanded
polynomial has a finite cost $C_{\rm filt}$ independent
of the sign choices. Its error on the omitted tail is
bounded by this cost times the omitted norm, at both
the actual and comparison evaluations. For each such
finite portion the implementation on the whole expression
has zero limit by nullity. The signed approximation on
the portion has vanishing error. Take the larger portions
to exhaustion at that fixed filter. For fixed grids and
completed rows use the observed version of the filter
on $U_0 V'$ and the same tail bounds. This proves (4)
without a growing polynomial cost on its second term.
Send $n_0$ to infinity, then $\epsilon$ to zero.

At a fixed period the diagonal can be chosen once for
these tests. For the increasing classes in Basic §2
include the finite numbers of extra rows needed at
each stage, the given charge tests and the higher
seminorms used in the joint expansions. Use the uniform
bounds on the deterministic profiles and square balls
at that stage. For a fixed retained level take the
cutoff onset for all comparisons at that level. For the
physical diagonal use first the retained comparison
error $C_{s,d,I}(a_s/a_{t-1})^{-1/20}$ and then the
cutoff error at fixed $t$. The sign selection in Probes
§2 uses only allowed profiles on these balls, so this
does not require selecting for uncountably many sign
sequences separately. In (4) with the physical diagonal,
bound the rescaled comparison on the omitted terms by
the microscopic physical marginal times the uniform
measured bound of Probes (7). This uses the second step
of Sewing on each fixed expanded term before removing
the auxiliary filter. The tail constant is uniform on
the chosen physical test balls.

For the original local period tests one can also take
the two limits in succession. In (2) and (4) use
[Volume (1)–(4)](../overlap_adjoint_20261205/overlap_joint_schedule_volume_dec26.md)
on fixed boxes with the original margins. On these
tests the active row bounds, $M$ for each fixed finite
part, the physical marginal bounds and the absolute
sums after truncation are uniform on large periods.
Use the fixed resolution filter with the common grid
argument, or, for extra profiles allowed to vary, the
uniform signed tests in the enlarged box. The signed
errors vanish in the **first** limit at each period.
For nullity in the ordered limits the complements must
be allowed in that order too. No convergence of an
arbitrary moving unit vector is assumed. See
[Graphs](graphs.md) for compactness at fixed period.

## 5. Changes of physical representatives

Use the parity-preserving local substitution and number
in [Null (12)](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md),
$F=e^r\Phi^*$, on the physical sources. Keep the
independent elementary variables and the charge test.
At each finite degree the change and its inverse are
finite sums of products on disjoint physical blocks.
Act on the physical variables in a **whole** coefficient,
including the scalar and all restricted products.
On product tests each block leaves the elementary
replacement (1) of Replacement unchanged. Its parity
is that of its input set. Thus reordering past a marked
slot gives precisely the sign computed before the block
was formed. The number terms are included in this same
permutation. Consequently on the changed products
each separate action is transported by $F D F^{-1}$,
with $D=D_H$ or $D_Y$. On independent sources this
acts by the same elementary substitution on the new
physical coefficient. If the charge test is supplied
as a function of the physical sources, pull back the
entire test with $\Phi$ before extracting coefficients.

For general joint tests the derivative and diagonal
restrictions in each physical block act on the entire
section in the original positions. The equality on
product tests extends by the expansion in §4, with the
higher seminorms for all those derivatives. In particular
subsequent identifications of positions require the
full product rule. The inverse change has the same
property. Since all such complementary physical tests
were allowed, nullity is transported in both directions.
The coefficients of the table and the common charge
normalization do not change. On a singleton plateau the
linear physical substitution is identity, the higher
blocks containing a charge profile derivative miss
the plateau, and an improvement curl pairs a symmetric
Hessian with an antisymmetric tensor. Use the fixed
reflected phases and scalar convention of
[Marked §5](../overlap_adjoint_20261205/overlap_marked_action_dec29.md).

This proves individual covariance on elementary arguments
beside the allowed retained physical representatives.
The Borel test is a dual argument. Its own derivative,
including variation of the conditional draw law, requires
a transpose on the original density. This proof makes
no interchange of a microscopic physical mark and the
retained prescription. It leaves that comparison and
the full E12.2 decision open.
