# Two variations of an actual connection

There is a subtlety in counting spacetime indices. At the level of
formal words one can count or replace each index. At the level of
labels the same polynomial may have many representatives. We
justify both operations by evaluating on a family of genuine
smooth inputs.

## Change of the inputs

For lattice axes $i,j$ set
$$
 f(x)=x+(s x_i+u x_i^2/2)e_j,\qquad
 r(x)=s+u x_i,\qquad r_k=[k=i]r.
$$
These are [`shear`](Pullback.lean#L32), [`rate`](Pullback.lean#L35) and [`componentRate`](Pullback.lean#L100). The map fixes
the origin and is smooth for all real $s,u$. We use it only for
pullback. Its derivative may be singular.

The new [smooth data](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/fa3cc575c22a579d39aab5ec513fa9926e0292f7/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L74-L106) in [`pull`](Pullback.lean#L164)
have the same Grassmann generators. Pull the potential back as a
one-form and compose each spinor coefficient with $f$,
$$
 A'_k=A_k\circ f+r_k A_j\circ f,\qquad
 \psi'_\alpha=\psi_\alpha\circ f .
$$
The spin label is a spectator in this operation. No spacetime
covariance of the measure is invoked.

The ordinary chain rule in [`composed_partial`](Pullback.lean#L114) and bilinearity
of the color cross product give [`pull_cov`](Pullback.lean#L203),
$$
 \nabla'_k(w\circ f)=(\nabla_k w)\circ f+r_k(\nabla_j w)\circ f .
$$
Differentiating the transformed potential in [`pull_pot_deriv`](Pullback.lean#L188)
also produces $[k=i][l=i]u A_j\circ f$. This term cancels in the
antisymmetrization. The quadratic bracket term vanishes by
[`cross_repeat`](Pullback.lean#L158). The resulting [`pull_curv`](Pullback.lean#L213) is
$$
 F'_{kl}=F_{kl}\circ f+r_k F_{jl}\circ f+r_l F_{kj}\circ f .
$$

## Any number of covariant derivatives

The expression type [`JetExpr`](Expressions.lean#L28) represents sums of letters with
multipliers $r$ and $u$. The rules [`tensor`](Expressions.lean#L47) and [`drag`](Expressions.lean#L52) start
with the curvature or spinor formula and apply [`step`](Expressions.lean#L40) in the
original order, with the first list entry acting last. In particular
$\nabla'_k(r w)=r\nabla'_k w+[k=i]u w$.
This last summand matters even at $s=0$ and $x=0$.

The two interpretations are linked by [`probe_step`](Interpreter.lean#L104),
[`probe_tensor`](Interpreter.lean#L125) and [`probe_drag`](Interpreter.lean#L139). One evaluates the transformed
fields pointwise, keeping a single Grassmann coefficient or the
bosonic value. The other substitutes $r(0)=s$ into [`emit`](Expressions.lean#L60).
[`probe_pack`](Interpreter.lean#L158) and [`pull_generator`](Interpreter.lean#L180) put all coefficients back
together, without applying any commutations to the order of the
letters. [`pull_identity`](Interpreter.lean#L187) identifies the unperturbed evaluation.

## Variations at the origin

The $s$ derivative at $s=u=0$ gives [`slide`](Brackets.lean#L28) and the $u$ derivative
at $s=u=0$ with $j=i$ gives [`bend`](Brackets.lean#L31). On a single letter their
rules are as follows.

* Replace one occurrence of $i$ by $j$ and sum over all choices,
  counting the derivative positions and both curvature positions.
  The spin index is never changed.
* For each derivative position equal to $i$, delete it and multiply
  by the number of $i$ positions to its right, including those of
  the curvature. Sum the resulting letters. For example, on
  $\nabla_i\nabla_i\psi_\alpha$ one obtains $\nabla_i\psi_\alpha$.

The rules follow from [`linear_der`](Expressions.lean#L156), [`quadratic_der`](Expressions.lean#L163),
[`slide_curv`](Brackets.lean#L48), [`bend_curv`](Brackets.lean#L55), [`slide_spin`](Brackets.lean#L60) and [`bend_spin`](Brackets.lean#L63).
Both actions extend by the product rule in [`slide_mul`](Brackets.lean#L42) and
[`bend_mul`](Brackets.lean#L45). They preserve color invariance. The first preserves
the filtration and the second lowers it by two, as proved in
[`slide_poly`](Weights.lean#L164) and [`bend_poly`](Weights.lean#L168).

The [scalar differentiation device](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/classical.md) works
through linear observations on the target algebra. [`linear_flow`](Expressions.lean#L185)
and [`quadratic_flow`](Expressions.lean#L199) give the derivatives of the individual
expressions. [`pull_linear`](Action.lean#L33) and [`pull_quadratic`](Action.lean#L43) lift them to
whole polynomials. If a raw polynomial vanishes on every smooth
input then its evaluation on each transformed input is identically
zero. Differentiating this identity yields [`slide_zero`](Action.lean#L53) and
[`bend_zero`](Action.lean#L62). This proves descent through the full classical
quotient.

The induced operators [`X`](Action.lean#L81) and [`H`](Action.lean#L88) use Euclidean indices. Both
[`X_rep`](Action.lean#L95) and [`H_rep`](Action.lean#L101) convert each such index to the lattice
index one lower modulo four, exactly as in the definition of
[the total derivative](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/02c0d9340bb75b56cd318cea21ff90b0130956fb/n1/research/mass_gap_u05_total_jets_20261231/Derivatives.lean#L132-L136).
