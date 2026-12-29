# A single window and a test using the exterior of the balls

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

## 1. One window suffices at every rank

Here is a convenient application of
[Setting](setting.md). Fix **one** window $[0,b)$
with $b\le Ca$, $0<b\le1/2$ and $q/b\le C_*$.
Use the space
$$
        V_b=E_{[0,b),+}\oplus\big(E_{[0,b),-}+\mathbb H g\big)
$$
with $g=0$ without a mark, and the actual $g$
of Setting with a mark.
If the local second eigenvalue test of Setting (2)
holds on $V_b$, then [Transfer (4)](transfer.md)
holds at arbitrary rank. In particular the test
requires neither a separate observation at a
larger window nor a bound on the number of
heights in the given one.

Take $\nu=1/2$, $\ell=2(M+1)$ and
$t=b/2048$. The target space with the extra
line is contained in $V_b$, since **the whole**
$g$ can be used at both thresholds. The
second eigenvalue test passes to a subspace
by min–max. The broad condition follows
by the last argument of Setting §3, applied
inside $V_b$. This proves all the hypotheses
at $t$. The $G$ cost increases by only $2048$.
Transfer §2 then includes the entire annulus
$[t,b)$ and all other positive heights.
The trace conclusion for *projected complete
moments* in this application is on $[0,t)$.
We have not estimated all raw coordinate
traces on $[0,b)$ by changing a threshold.
It is the ordinary sharp comparison that
is on the whole spectrum.

## 2. A second sufficient test

There is another version on a single window,
incomparable with a small absolute upper bound
on the second eigenvalue. Take $V_b$ as before.
Suppose $\Gamma\ge1$, $\Gamma\le C_*$.
For any union $A$ of at most $M+1$ balls of
radius $64h$ about lattice sites, and each
ball $B$ in that list, allow a chiral quaternion
line $D_{B,A}$ supported in $B$, or the zero
space, such that for all $v\in V_b$
$$
     \|(1-\Pi_{D_{B,A}})\mathbf1_B v\|
                      \le\Gamma\|\mathbf1_{A^c}v\|.                 \tag{1}
$$
Lines can depend on the **entire list**.
This tests how well all but one local direction
can be recovered from the exterior of that list.
The right side can vanish on a fully localized
line. The geometric test does not require
nonzero tails for every direction.

Under (1), [Transfer (4)](transfer.md) again
holds at arbitrary rank, as do the projected
moment bounds on the following inner window.
Set
$$
  \nu=(1+(M+1)\Gamma^2)^{-1/2},\qquad
  \ell=2(M+1),\qquad t=b\,\nu^4/128 .                              \tag{2}
$$
For each union impose orthogonality to its
chosen lines. On this subspace, of complex
codimension at most $\ell$,
$\|\mathbf1_A v\|^2\le(M+1)\Gamma^2
\|\mathbf1_{A^c}v\|^2$. This proves Setting (3)
on the broad minus space. The same argument
gives a surviving trace of at least
$\nu^2(R-\ell)$ on the positive plus target
after the old-ball deletions in Extension.
Use balls of radius $64h$ encompassing those
deletions. This trace bound follows by
summing on any orthonormal frame of the
surviving subspace, and completing it to a
basis. Apply the large-rank argument when
$$
       \nu^2 R\ge128 J_0(2M+2+\ell).
$$
Otherwise rank is a $C_*$ cost. In this
large-rank case $R\ge2\ell$, so the
sixteen shifts retain at least
$\nu^2 R/32$. The same two trims retain
$\nu^2 R/64$. Thus the bound for $K$ in
[Extension (5)](extension.md) becomes
$\nu^2D\sqrt R/8$. The final gain in
Extension (1) is now $\nu^4D\sqrt R/32$,
which still pays (1) of Transfer with a
$C_*$ factor, as long as the number of
cores is a $C_*$ cost. The changed trace
and matching constraints are accounted
for in [Cutoffs](Cutoffs.lean).

The analogue of Recovery under (1) is
proved next. It does not require a small
second eigenvalue on the cores.

## 3. Increase the number of occupied sets

For this proof divide each axis into
$\lfloor d/r\rfloor$ boxes, $r=h/(16M)$,
of lengths in $[r,2r]$. Use whole boxes
without margins. Write $J_2=\lfloor d/r\rfloor^4$.
A *group* is a union of at most $M$ boxes,
of diameter at most $4h$. Use only nonempty
groups of lattice sites. Consider $j$ groups
at mutual distance at least $r$ and fix
a surjective assignment of the $m$
ordinary positions to them. Denote by $L_j$
the supremum of the Hilbert norms of the
tensor on such products, with the full
coordinate spaces on their groups. Use the
star tensor of Transfer §1, supported in
$V_t\subset V_b$. Take a zero bound for a
nonexistent assignment. The case $m=0$
needs no groups.

For any collection of $j$ groups choose one
site of each and the $j$ balls of radius
$64h$ about those sites. On each group
$C$ restrict the corresponding line of
(1) to $C$, then project to $U_C=\mathbf1_C V_t$.
Its resulting span, denoted $D_C$, is zero
or a chiral quaternion line. For the residual
projection $Q_C$ in $U_C$ off this span,
$$
        \|Q_C v\|\le\Gamma\|\mathbf1_{A^c}v\|
                            \qquad(v\in V_t).                      \tag{3}
$$
Indeed restricting and projecting are
contractions and annihilation of the
resulting line kills the original leading
term. Use a chiral paired orthonormal basis
of $U_C$ containing the designated line
when present.

Let $H_*$ be a common upper bound on
the star tensor on **restricted** lists
as in Packets for any such disjoint groups
and frame choices. This bound is available
from Transfer §1 **before** using any
recovery step. More explicitly, the
omitted-block expansion there applies to
any one such restricted list norm. Its
plus frame dimension costs at most
$J_2(R+k)$. Group diameters, mutual
distances and newly appended sites meet
Extension §1 with $\rho=\min(r,h/(64M))$.
Use the gain just proved in §2. Thus
$H_*\le C_* A_I$, uniformly over the
choices, directly by Packets (2).
There is no dependence on $T^\circ$ in
this estimate.

In the product norm for the given assignment,
the part where every repeated group uses
only its designated line is bounded by $H_*$,
by alternation. All remaining terms have
a slot with $Q_C$ in a repeated group.
Relax the other slots to the full group
spaces. For one such slot apply (3) after
fixing all other coordinates. Its squared
norm is bounded by $\Gamma^2$ times the
sum over that slot in $A^c$. Split the
latter by fine-position boxes of the new
grid. Each box meeting $A^c$ is at distance
at least $r$ from **all** the old groups,
since it has diameter at most $4r$ and
each old group lies within $4h$ of its
center. Extend the slice on that box to
the whole box. The original group of the
moved slot is still occupied. Hence the
new assignment has $j+1$ groups.
For $1\le j<m$ this proves
$$
       L_m\le H_*,\qquad
       L_j^2\le H_*^2+m\Gamma^2 J_2 L_{j+1}^2 .                   \tag{4}
$$
Every use of the estimate can choose new
designated lines. This is why the lines in
(1) need not be simultaneous for different
lists. We kept the other slots as **full**
group spaces on the right.

Finally split the full squared norm by the
at most $J_2^m$ assignments of positions to
boxes. In each assignment join occupied
boxes at distance less than $r$ and take
the connected components. Each component
has diameter at most $5mr\le4h$, with at
most $m$ boxes. Distinct components have
the required separation. Enlarging each
slot to its entire component bounds this
summand by one of the $L_j^2$. Since $m$
is fixed, iteration of (4) proves
$T^\circ\le C_* A_I$. The rest of
Transfer applies without change.

## 4. How to check (1) on finite matrices

Use an orthonormal frame $U$ of $V_b$. For
each $A,B$ form the positive Gram
$H=U^\dagger\mathbf1_{A^c}U$.
For $\epsilon>0$ consider
$$
          \mathbf1_B U(H+\epsilon I)^{-1/2}.
$$
The second quaternion singular value is
at most $\Gamma$ for every $\epsilon>0$
if and only if (1) holds. One implication
follows by applying (1) to the columns
after precomposition and taking the
operator norm, then using the singular
value variational principle. Conversely
remove the leading left quaternion line
for each $\epsilon$. This gives the
squared right side of (1) with an additional
$\Gamma^2\epsilon\|v\|^2$. The compression
respects chirality and the paired structure.
Choose a chiral leading line even at ties.
In the fixed finite space the projections
onto these lines have a convergent
subsequence as $\epsilon\downarrow0$,
with limit of the same type. Passing to
that limit gives (1), also on $\ker H$.
The tests and resulting event are Borel,
using only a countable list of $\epsilon$
tending to zero. All inverses here are
for a finite geometric diagnostic.
