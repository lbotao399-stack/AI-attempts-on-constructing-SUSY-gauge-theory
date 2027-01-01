# Testing the square with periodic spin and no periodic Ward hypothesis

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We give an alternative to the
one-point null and expansion comparisons of [Periodic rows](periodic-rows.md).
In this argument the periodic comparison to a massless overlap
correlation is needed only for a **single separated pair of mass
marks**, if one uses that route to prove the signal. In particular
we need no periodic marked estimates on a current, an equation
or the 11/2 primitive. We specify the required antiperiodic
bounds and which period they concern.

## 1. Data in the antiperiodic theory

Use the original four-axis AP selection of [Square shell](square-shell.md),
including the stated physical hypotheses and fixing one chirality.
Write $\omega$ for its four-space functional. Choose a fixed
torus of side $d$ for the comparison, with $d/a_0\ge32$ even
on the common grids. The parameters at the bare end are those
of the boxes selecting $\omega$. On the side $d$ use the **paired**
integrals $D_A,D_T$ of [Spin reflection](spin-reflection.md),
with one common positive factor (it may depend on the regulators).
Their low-field insertions are the retained starts with numerical
coefficients of the AP calibration. Take the cutoff limit in the
selecting box first at fixed retained depth, then let the retained
depth increase, and then take the selected volume limit. It is
enough throughout to take these limits on subsequences of the
finite tests, or use iterated bounds. All resolutions $l$ in
Square shell are fixed through these limits.

Here are sufficient AP inputs. A reading below denotes the limit
of a **compensated**, possibly unnormalized reading.

1. $D_A(1)\le B$ in upper limit. The filled readings on separated
   smooth words needed below are bounded at each fixed resolution.
   They have the separated local current identities with the
   physical normalization. Precisely, inside a small chart an
   insertion $\mathcal J(\partial h)$ is zero away from the
   other fields. A cutoff $F$ equal to one near a single field
   $V$ and supported in the chart gives the replacement
   $\mathcal J(\partial F)V=qV$ beside separated exteriors.
   For this last assertion we need only $V=\varphi$ and its
   $7/2$ descendants $a_\mu$ with $q\varphi=0$,
   $q a_\mu=\partial_\mu\varphi$. Use the same chirality as
   in the square, or reflect the whole calculation. The identities
   include the full scalar. No assertion about a charge acting
   globally around an AP cycle is assumed.
2. Choose one center $o$ in a small cell interior, a site
   common to all levels. For $\mathcal W_l$ of Square shell (3) put
   \[
          E_l=\mathcal W_l(o)-\xi\,1 .
   \]
   For at least one system of cuts with uniform margins around
   this cluster, require
   \[
                     D_A(\mathcal D_c E_l)=o(1) \quad(l\to\infty).
                                                                    \tag{1}
   \]
   It suffices to use just the AP separated-cluster estimate
   in §3. The fitted charge columns here are determined from
   $\omega$ as in Square shell, not fitted on a periodic signal.

If $d$ is below the selected AP periods these are estimates at
an **additional finite AP side**, using the same bare couplings
and the same field lifts. A bound stated only for the retained
period sequence does not automatically apply. In particular
there is no use of reflection positivity to *increase* a period.

## 2. The identity and the sign

Let $f,g$ be fixed unit bumps in disjoint balls, chosen together
in a chart of diameter below $d/20$ containing the center tests
and the small products. Write
\[
          b=D_T(1),\qquad s=D_T(\varphi(f)\varphi(g)).
\]
Then, along every joint limit as above,
\[
                   |b|\le B,\qquad s=b\,\xi .                         \tag{2}
\]
In particular a lower bound on $|s|$ by a fixed $\Delta>0$
implies $\xi\ge\Delta/B$ in the real nonnegative physical
orientation. This last sign uses the **physical** pure-pair
calibration. The paired integral with comparison mass need
not be positive on this word. Its role is to transport absolute
bounds.

**Local identities.** For the divergence use a product of small
patches with $\mathcal J(\partial h)$ and the spectators.
For the shell use the one cell polynomial
\[
                \mathcal J(\partial F)V-qV
\]
in fixed field order. Keep the support of this difference
within the small chart. Include only separated spectators
outside the support of $F$, disjoint also from the varied field.
For divergence split the test function into a sum by a partition
away from the other fields, differentiating each entire summand.
All configurations needed here consist of the chart, or that
chart and one further small patch. In each coordinate circle
choose two opposite planes avoiding both sets with positive
margin. Indeed modulo $d/2$ the two excluded intervals have
total length less than $d/5$ after a small enlargement, and
the grid spacing is at most $d/32$. Each set is in one cell,
possibly the same cell as the other. Keep the cut system for
that reading fixed as the retained buffers shrink.

In (1) of Spin reflection the cell containing the difference
then gives zero in the AP limit. In the filled word leave the
original difference intact and expand all other copies. Use
the AP identity with all these factors included in the exterior.
The fixed positive margins and reflection ensure separation,
and the reordering sign is common to the two terms. This
argument requires no covariance of a chosen supercharge under
the reflections, since only the original occurrence has to
be removed. The other cells have bounded readings. Thus both
local identities hold on $T$ in the indicated tests. This
argument applies also to an odd divergence with an odd exterior
in a different cell.

**Complement.** For a flux around a whole word inside the
chart replace $F$ by $F-1$ on the periodic torus. Its derivative
is unchanged, and a partition as above gives zero. This
proves $D_T(H_{l,j})=0$ for every shell in Square shell, at
each fixed $l$.
For a pair $a_\mu,\varphi$ sum two disjoint local cutoffs.
The flux is zero by the same complement. Apply the local
identities with the Koszul sign on the second field. It follows
that both profile derivatives of the $\varphi,\varphi$ pair
vanish on disjoint supports. The use of $F-1$ in this step
is precisely where periodic spin enters.

All unit pairs used in the angular quadrature thus have the
same value $s$. For a direct proof use the three profile
changes in [Magnetic comparison (1)](magnetic-comparison.md)
inside the chart. For each change the difference is a
divergence off the unchanged bump, since the complement of
that ball in a larger chart ball is connected. The angular
inputs may be chosen supported in disjoint balls. No symmetry
of the torus under continuous rotations is needed. Consequently
$D_T(\mathcal W_l(o))=s$. By (4) there and the empty-word bound,
\[
              |s-b\xi|\le B^{15/16}
                         D_A(\mathcal D_c E_l)^{1/16}.               \tag{3}
\]
Let $l$ increase. This proves (2). If limits do not exist,
take sequences approaching a proposed failure, extract the
bounded finitely many readings for each fixed $l$ and then
diagonalize over $l$. The same proof gives zero ordered
limsup of the left side of (3).

## 3. A sufficient AP estimate at the comparison period

Here is a derivation of (1) from two AP bounds. It uses **one
mesh center** $o$ rather than integrating a potentially
placement-dependent coefficient against a smooth test.

* Use the common short clusters and the bound for several
  separated clusters [Energy norm (7)–(8)](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md)
  at this $d$, with compensation, no vacuum division and the
  **same** subtractions as for $\omega$ at the chosen places.
  Orders through six suffice. Only up to sixteen groups are
  used. Include one-label clusters for changes of scale in
  each cell. We need (8) also on reflected clusters with the
  reflected constants. Use the bound in $\omega$ beside the
  fixed separating tests as in [Expansion (16)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md).
* Center local output fields by $\omega$. Its null space
  through six, and the reflected nulls, vanish beside
  separated smooth tests on the comparison AP torus. At
  each fixed resolution the other clusters can simply be
  expanded into smooth tests for this purpose.

In detail, take the fixed separation parameter in Energy
norm (8) smaller than the distances between the images of
$o$. For one of the normalized columns $Z=P_l^0,H_{l,j}$
write the actual short-cluster identity at that site as
\[
       Z(o)=\alpha_Z\,1+\overline O(L_Z;\psi^{l,o})+R_Z .
\]
Here $\psi^{l,o}$ is a common unit-mass output bump and
$L_Z$ is projected to the fixed complement on the quotient
through six. If centering the low factors, use the subset
expansion in the proof of Expansion Theorem 2, absorbing
its numbers into $\alpha_Z$. All costs below are per cell
in (8), including in mixed products. The remainder costs
at most $C M^{-6-0.9}$. Indeed the factor per cluster is
$C\Xi_l^C M^{-7+0.015}$ with $\epsilon=1/100$, where
$\Xi_l$ is the slow factor of Expansion (5). The normalized
current and odd-word column has bounded thin coefficients
as in Square shell §3. The normalized mass pair costs at
most $C M^{0.04}$. Absorb fixed powers of slow factors in
$M^{0.01}$. The scalar satisfies
$|\alpha_Z-\omega(Z)|\le C M^{-6-0.9}$ by the same estimate
in $\omega$ with empty exterior.

It is important that **only** the expansion at $o$ has
been used. In $\omega$ we can translate the entire result
to any center $y$, including the output with these very
coefficients, by inversely translating the fixed exterior.
The bounds are uniform on the compact translated lists.
Integrating these translated identities against the
separating profiles gives the fixed row matrix with these
profiles convolved with the reflected bump at level $l$.
This matrix converges to the separating matrix by smoothness,
so its left inverse is bounded. Combine the identities with
the coefficients of $\mathcal W_l$, of norm $O(M^{6.1})$.
By Square shell (3), inverting this matrix shows that the
combined vector is $O(M^{-0.8})$. The combined scalar less
$\xi$ is of that same order by the empty tests. We have
neither convolved a rapidly varying coefficient nor used
translation invariance of the comparison torus.

Finally $\overline O(L;\psi^{l,o})$ costs $C|L|$ uniformly
in $l$ on the AP torus in the mixed readings. Here is the
reason. Use the telescope [Energy norm (14)](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md)
at $o$ with order six. Its coefficient maps have uniformly
bounded products by Expansion (22), determined in $\omega$.
The starting term is a fixed smooth field. Each difference
at level $n$ is a sum of one-label short clusters at $o$
plus their centering constants, modulo the same nulls.
The integrals of these clusters in $\omega$ bound the
centering constants. In units $a_0=1$ the sum of the costs
at that level is at most
$C |L|\Xi_n^C a_n^{-6-0.02}a_n^{7-0.015}$, by the thin
inverse bound [Ring (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md)
and the neighboring interior ratio bound of Expansion §2.
These costs sum geometrically after allowing a small power
for $\Xi_n^C$. Start late enough to keep the supports in
the assigned cells. The same decompositions work on the
reflected copies. Products of the sums are controlled by
the simultaneous estimate, since each selected summand
uses only one group per cell. Thus the full $E_l$ costs
$C M^{-0.8}$ per cell, giving $O(M^{-12.8})$ in (1)
and $O(M^{-0.8})$ in (3).

The result trades the periodic marked estimates through
dimension six for AP estimates with up to sixteen times
as many separated fields. It avoids any claim of a positive
periodic paired vacuum, and uses no Ward identity of an
auxiliary microscopic action. A strictly nonzero limit of
the paired signal still needs proof. A route using the
massless pair must compare it to this specific paired
reading on the same couplings.
