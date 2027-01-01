# Coefficients, exterior values and a choice of representative

Throughout, $R$ is one renormalization of the stipulated trajectory. Write $R(V)_{i,N,\gamma}$ for the raw polynomial beside profile derivative $\gamma$. For each $i,N$ let $K_{i,N}$ be the kernel of all evaluations
\[
 F\longmapsto \operatorname{exterior}\big(\operatorname{polyAt}(a_N,U,x,F_{i,N,\gamma})\big)
\]
as $\gamma,U,x$ vary. This uses every configuration. In particular, equality on a set of full vacuum measure would be a different hypothesis. Say $S\sim R$ if $S(V)-R(V)$ belongs to every $K_{i,N}$ for every label $V$.

## The exact observation statement

The exterior algebra carries the turn induced by the diagonal action on rows. On each unit row this is its spin phase. [Free algebra induction](NullTwist/ExteriorAction.lean) therefore identifies evaluation of a turned polynomial with the exterior turn of its evaluation. In particular every $K_{i,N}$ is stable.

For $S\sim R$, linearity in every test and the finite union of the derivative supports give exterior equality after smearing. Two further identities are needed for actual expectations.

1. At **every real mass**, Berezin evaluation on a raw word agrees with the field ket on its exterior class. First use the ordered list of unit rows, then extend from monomials by linearity. See [AllMass](NullTwist/AllMass.lean).
2. The exterior class after internal ordering is the contact action on the exterior class before ordering. This follows on each monomial from the full contact formula and extends linearly. See [Quotient](NullTwist/Quotient.lean).

Hence internal ordering respects exterior equality, as do products in the original order and all scalar subtractions with the same scalars. Integration uses the same denominator. [Readings](NullTwist/Readings.lean) gives exact equality of the plain and ordered words, the individual means, and both centred correlations. There is no separation assumption here. [System](NullTwist/System.lean) and [Data](NullTwist/Data.lean) carry the remaining estimates to the equivalent fields, including their quantified implications for all word witnesses and all associated theories. The two maps $P.R,D.R$, the auxiliary data, the trajectory, and the operation on labels stay fixed.

## A sharp distinction on one fixed generator

Let $B_{ab}=\sum_m X_{a m}X_{b m}$, with both undifferentiated gluinos at one site. Set
\[
 H=B_{02}+B_{20},\qquad W=[B_{01}].
\]
Both are colour singlets of weight six. The coefficient of $X_{00}X_{20}$ in $H$ is one. The two orders cancel under exterior evaluation on every configuration, with the same lattice scaling for each term. The [letter calculation](NullTwist/Bilinear.lean) gives $TH=H$ and the [label calculation](NullTwist/Dual.lean) gives $QW=-W$. The upstream free-field test shows $W$ survives even the free null quotient. In particular $W$ is nonzero. Choose a complex linear functional $b$ with $b(W)=1$ and average it with parity, which fixes $W$.

Add $b(V)H$ only beside the empty derivative profile and only when $a_N\le1$. This gives $S\sim R$. There are no nonzero labels of weight at most five. At all greater weights the insertion obeys the original subpower bounds, with the old constants increased by fixed label-dependent constants. See [Size](NullTwist/Size.lean) and [Shift](NullTwist/Shift.lean). When $R$ is aligned this example also preserves fermion parity.

For $P_{-1}W=4W$ the perturbation is $4H$. Literal matching for both maps would give $4H=-4H$, contradicting the nonzero coefficient. Thus any aligned map has an equivalent representative failing the raw condition at all sufficiently small spacings, on the same generator. More generally [`companion`](NullTwist/Companion.lean) takes any given map. If it already fails the late test, keep it. Otherwise shift it and intersect the two late conditions to reach the same contradiction. The construction works on the existing filtration and keeps the original configuration space.

## Which maps admit a matching representative?

Fix a spanning set $G$. In the following, eventual means first sufficiently large $i$, then sufficiently large $N$ for that $i$. Write $Z$ for the submodule consisting of families eventually in $K_{i,N}$. The [criterion](NullTwist/Criterion.lean) says
\[
\begin{aligned}
 &\forall W\in G,\ z^4=1,\quad TR(P_z W)-zR(P_z W)\in Z\\
 &\quad\Longleftrightarrow\quad
 \exists S\sim R,\ \forall W\in G,\ \mathrm{Late}(S,\{W\}).
\end{aligned}
\]
The implication from a witness is immediate from stability of $K_{i,N}$. To obtain a witness, the [average argument](PROOF.md) gives $\overline R(V)-R(V)\in Z$ for every $V$. Taking $\overline R$ alone could change the early lattice observations. The following construction retains them all.

* For each dimension level $L_n$ choose a finite spanning set. Intersect the eventualities on this set first in $i$ and then in $N$. Linearity gives $(\overline R-R)(L_n)\subset K_{i,N}$ eventually. The [switch](NullTwist/Switch.lean) $M_n$ uses $\overline R$ on precisely the pairs where this inclusion holds and $R$ on all others. At a given pair the choice is common to all labels. This yields one linear map with the original bounds, using the maximum of the two constants. It preserves the exterior values on $L_n$ at every pair.
* Let $p_n$ project onto $L_n$ and fix $L_n$ pointwise. The nested filtration implies that $p_n$ preserves every level. Form $A_0=M_0$ and
  \[
  A_{n+1}(V)=A_n(p_n V)+M_{n+1}(V-p_nV).
  \]
  Each step preserves the bounds and agrees with $A_n$ on $L_n$. For $V\in L_{n+1}$ it preserves the exterior value of $R(V)$ everywhere and agrees with $\overline R(V)$ literally eventually. These two assertions follow by adding the two parts, using only finite intersections.
* [Glue](NullTwist/Patch.lean) the stabilized restrictions along the exhaustive filtration as in the original one-map argument. The resulting $S$ is a renormalization. For each fixed level it eventually agrees with $\overline R$ on that whole level by a second finite spanning argument. Since $P_z$ preserves the level and $\overline R$ is aligned, this gives raw matching uniformly there.

[Uniform](NullTwist/Uniform.lean) also proves that on a **fixed** map the literal test on a spanning collection and the test uniformly on each finite level are equivalent. Repeat the average argument with the error space of families eventually equal to zero as raw polynomials. In this case the original map already agrees eventually with its average on each level.

The exterior test implies the separated one. Indeed split a family in $Z$ into the part retained where it belongs to $K_{i,N}$ and the rest. The first part is exterior zero everywhere. The rest is eventually zero at the coefficient level. Both are in every separated radical. The proof gives no converse for this implication.

## The construction inputs

[Restore](NullTwist/Restore.lean) accepts the remaining original data in the form of a function from the former charge leaf to the corresponding character record. Its argument is supplied independently by `exterior_charge`. On the residual route change only $o.R0$. At zero mass change $o.R$ and $o.R0$ to the same new witness, preserving their literal equality. Neither scalar changes. [Endpoint](NullTwist/Endpoint.lean) exhibits both a passing and a failing choice with these same data, conditional on the given inputs. This is an existence result inside one exterior equivalence class. It neither constructs the interacting data nor rules out a preferred choice in the original schedule.
