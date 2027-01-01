# Uniform relative gauge fixing on the actual doubled torus

[Verification](VERIFY.md) · [Nonlinear Hessian](SMALLCHART.md) · [Actual extrema](OPTIMUM.md) · [Real quadratic action](WHITNEY.md) · [Group paths](TREE.md) · [Tree measure](TREEHAAR.md) · [Haar coordinates](REDUCTION.md) · [Construction](CONSTRUCTION.md)

This verifies the coercivity assertion of the
[relative tree gauge note](../native_referee_source_packet130_20261230/PR1639-target-hard-two-relative-tree-gauge-flat-fiber-Hessian-gap-dec30.md)
(blob `bd53550d7ab420177841789b27ad1fb67c6634c3`).
It also gives a global estimate on the **nonlinear** group variables.
All constants below are independent of the period, including period
one. The namespace is `ChargeLimit.Forest`.

## Section and exact constraint

Write every fine site uniquely as $y=s_x+b$, $s_x=2x+1$,
$b\in\{0,1\}^4$. A tree edge starts at $(x,b)$ and goes in
direction $i$ if $b_j=0$ for all $j\ge i$. At each nonroot corner
the [parent](ChargeLimit/ForestOrder.lean) clears the largest set bit.
For any group, set $t(s_x)=1$ and along tree edges set
$t(y+e_i)=t(y)U_i(y)$. Then $U'_i(y)=t(y)U_i(y)t(y+e_i)^{-1}$
is one there. The [path construction](ChargeLimit/ForestWalk.lean)
and [uniqueness theorem](ChargeLimit/ForestUnique.lean) show that
this is the unique anchored transformation with that property.
Two fields have equal reduced representatives exactly when they
differ by an anchored transformation.

[Every two-link product](ChargeLimit/ForestGauge.lean)
$V_i(x)=U_i(s_x)U_i(s_x+e_i)$ is unchanged. The first half is a tree
edge. The second half in this gauge is precisely $V_i(x)$.
The [SU(2) specialization](ChargeLimit/ForestSU2.lean) uses
`Paper.gaugeTransform` and `Paper.fermionLinks`.

## Global nonlinear bound

Write $l(g)=\|g-1\|_{\rm op}$ and define the reference link
$R_i(x,b)$ to be one when $b_i=0$, and $V_i(x)$ otherwise.
For **any** fine SU(2) field in tree gauge one has
[`fixed_wilson`](ChargeLimit/ForestWilson.lean) and
[`control`, `exact_fiber`](ChargeLimit/ForestSU2.lean) as follows.

\[
 \begin{aligned}
 \sum_{x,b,i} l(U_i(s_x+b) R_i(x,b)^{-1})^2 &\le 32 S_W(U),\\
 \sum_{y,i} l(U_i(y))^2
   &\le 64 S_W(U) + 16\sum_{x,i} l(V_i(x))^2 .
 \end{aligned}
\]

Here $S_W=4\sum_{y,i<j}(1-\Re\operatorname{tr}U_{ij}(y)/2)$.
The [first bound](ChargeLimit/ForestTotal.lean) gives the sharper
constant 32 directly on $V=1$. In this fiber every zero-action field
is in the anchored orbit of 1. No chart radius or positively weighted
support restriction occurs in the bound.

## Proof by moving one or two links at a time

The calculation uses only a conjugation-invariant symmetric
subadditive length that vanishes at the identity.

* Fix $x,i$. Let $C_{ij}$ be the sum of squared lengths of the
  $ij$ plaquettes starting at all 16 corners of this cell. Moving
  one link across a tree direction $j$ with both side links fixed
  costs at most $\sqrt{2 C_{ij}}$. The same bound holds for two
  consecutive links. Their [rectangle](ChargeLimit/ForestLength.lean)
  is the product of a conjugated far plaquette and the near one.
  Their [starting corners are distinct](ChargeLimit/ForestCell.lean).
* For $b_i=0$, [move the two-link product](ChargeLimit/ForestPair.lean)
  to the prescribed one at the root. Clearing the largest set bit
  uses tree sides at the **two ends**, including the end in the
  neighboring cell. This never assumes the intermediate side link
  is one.
* [For a single edge](ChargeLimit/ForestResidual.lean), clear larger
  set bits than $i$ by single plaquettes. If the largest remaining
  bit is $i$, its incoming half is a tree edge, and the previous
  product estimate applies. Otherwise the edge itself is in the tree.
  [Induction](ChargeLimit/ForestInduction.lean) bounds the residual
  length by $\sum_{j\in B_i(b)}\sqrt{2C_{ij}}$ with
  $B_i(b)=\{j\ne i:b_j=1\}$.
* Cauchy–Schwarz and [the corner counts](ChargeLimit/ForestCount.lean)
  use $\sum_{b:b_j=1}|B_i(b)|\le16$ (eight single hits and four
  double hits per other bit). Summing gives the constant 32 against
  the sum of squared plaquette lengths over ordered planes. This
  equals $S_W$ exactly. The [second estimate](ChargeLimit/ForestMass.lean)
  uses the eight appearances of each nontrivial reference link.

## The linear Hessian and the minimizing representative

For the additive real group take $l(u)=|u|$.
[The identification](ChargeLimit/ForestLinear.lean) gives the literal
forward curl, the sum of the two halves, and the gauge shift by minus
a gradient. The [unique anchored potential](ChargeLimit/ForestRooted.lean)
vanishes at the coarse roots. For any tree-fixed direction $D$ with
zero coarse data one obtains $\|D\|_2^2\le32\|dD\|_2^2$ in ordered
plane units. With the Wilson coefficient $\|dD\|_2^2/4$, the resulting
Hessian lower bound is $1/64$ in the real velocity coordinates.

The [linear section](ChargeLimit/ForestMinimizer.lean) and
[three-color form](ChargeLimit/ForestColors.lean) give a unique
tree-fixed minimizer $D_*(A)$ whose restriction is $A$, with a
volume-independent estimate for every tree-fixed $D$ over $A$,

\[
 \|D-D_*(A)\|_2^2
 \le 32\left(\sum_a\|dD^a\|_2^2-\sum_a K(A^a)\right).
\]

Here $K$ is the [ordered Schur energy](WHITNEY.md). The nonlinear
length bound does not by itself assert convexity of a finite-angle
action, analyticity of a stationary point or localization of its inverse
Hessian.
