# Homogeneous labels, the bare map and the charge test

All weights below are doubled. Write $T$ for the chiral quarter turn of a raw polynomial and $t$ for the induced operator on labels. On coefficient families $T$ acts entrywise, with no action on the derivative list. The notation $i$ for a period index will be distinguished from $\mathrm i=\sqrt{-1}$.

## 1. A splitting compatible with the equations

On the free associative polynomial algebra retain exactly the coefficients of words of weight $m$. Denote this projection by $p_m$. It preserves gauge invariance, commutes with the four antilinear reflections, the plane rotations and $T$, and takes any polynomial in the filtration to the stage $m$. These statements alone would not imply that it descends through the classical relations.

For a real parameter $b$, replace a smooth field by
$$
 A'_\mu(x)=b^2 A_\mu(b^2x),\qquad
 \psi'_\alpha(x)=b^3\psi_\alpha(b^2x).
$$
Each derivative supplies $b^2$, each curvature supplies $b^4$, and both terms of a covariant derivative have the same weight. [The evaluation identity](WeightTurn/Action.lean) follows letter by letter at arbitrary derivative order, then by multiplication in the given order. The radial condition is pulled back unchanged, the Maxwell expression acquires $b^6$, and the Dirac expression acquires $b^5$. This is verified in [Maxwell](WeightTurn/Maxwell.lean) on the real potential and the original spinors. Therefore the classical relations and the kernel of evaluation on free solutions are both stable under dilation $D$ at $b=2$.

For a fixed polynomial there are only finitely many weights. To extract weight $m$, apply $D-2^j$ for every other weight $j$ present. The surviving scalar $\prod_{j\ne m}(2^m-2^j)$ is nonzero. The [induction](WeightTurn/Isolate.lean) works in any $D$-stable complex subspace. Thus $p_m$ descends to a projection $P_m$ of `Label`, and membership in `freeNull` can be checked separately on all its components.

The [windows](WeightTurn/Windows.lean) $Q_n=\sum_{m=0}^nP_m$ fix the stage $n$, have image there and satisfy $Q_nQ_j=Q_{\min(n,j)}$. The difference of consecutive windows is exactly $P_{n+1}$. The projections are simultaneously compatible with the symmetries above and with parity. Every sum used below is finite on its input. Neither a completed direct sum nor a bound on all weights at once is involved.

## 2. A global representative and the switch

First split the linear surjection from the union of the gauge-invariant polynomial stages onto `Label`. Use the parity and reflection averages of [OneMap](../lattice_gap_dag_20261229/LatticeDag/OneMap.lean) to keep a right inverse $B_0$ commuting with those operations. Since $T^2$ and $t^2$ act by parity, the partner operation $B_0\mapsto TB_0t^{-1}$ now squares to the identity. Its mean with $B_0$ is still a right inverse and intertwines the quarter turns. The real averaging coefficient is essential for the antilinear identities. Finally take the diagonal part
$$
 B V=\sum_j p_j B_1 P_j V.
$$
Each summand represents $P_jV$. This gives [`exists_lift`](WeightTurn/Lift.lean), including filtration, injectivity of the representative and all four reflection identities. The construction uses a choice of section. Its properties do not specify a unique section or an interacting normalization.

For each weight $d$ take a complex-linear column $J_d$ with values in the original families of finitely supported derivative lists. Only its restriction to $P_d V$ is used. For the region $s(d,i,N)$ form
$$
 R_{iN}V=\sum_d
 \begin{cases}
   (J_dP_dV)_{iN} & s(d,i,N),\\
   \mathbf{1}_{\gamma=[]}\,B P_d V & \text{otherwise}.
 \end{cases}
$$
The second line denotes the singleton stencil. At a fixed lattice the choice is made per summand, independently of the label being decomposed. This is the order in [Step 2 of the common renormalization](../one_renormalization_20261230/README.md#step-2-one-map-for-all-dimensions). A choice depending on the highest nonzero component of the whole input need not be linear.

[`Priced`](WeightTurn/Switch.lean) asks for the original polynomial and coefficient bounds at weight $d$ on active entries only. A fixed bare coefficient satisfies its bound since the positive sequence $a_N$ is bounded above and a nonzero monomial has weight at most $d$. To raise an estimate from $d$ to $n\ge d$, multiply its absolute constant by $B_*^{(n-d)/2}$ for $B_*\ge\sup_N a_N$. This follows from $a_N^{(n-d)/2}\le B_*^{(n-d)/2}$. [Budget](WeightTurn/Budget.lean) then sums the finitely many estimates. Reflection and charge compatibility reduce exactly to those of the active pure rows, by [Glue](WeightTurn/Glue.lean) and [Mirror](WeightTurn/Mirror.lean).

## 3. The phase of every coefficient

With the chosen spin convention, composing the four actual reflections in order $0,1,2,3$ gives coordinate inversion $I$ on polynomials and labels. The [spin calculation](WeightTurn/Four.lean) keeps complex conjugation at each step. For every word the generators give $I p_m=\mathrm i^m T p_m$. The same identity descends to $I P_d=\mathrm i^d tP_d$ on labels.

Fix a lattice, a pure label $P_dV=V$ and a derivative list $\gamma$ of length $k$. Set $A_m(V)=p_m(R_{iN}V)_\gamma$. If the map obeys the reflection identities at this lattice, the derivative signs in the four reflections multiply to $(-1)^k$. Consequently
$$
 \mathrm i^d A_m(tV)=\mathrm i^{m+2k} T A_m(V).
$$
The square of the spin action gives $(-1)^d A_m(V)=(-1)^m A_m(V)$. A nonzero entry also requires $6\le m\le d-2k$ by the gauge-invariant polynomial bound and `polyDim_five`. Thus the multiplier is $-1$ precisely on the possible exceptional entries
$$
 6\le m,\quad m+2k+2\le d,\quad d-m-2k\equiv 2\pmod4.
$$
For example $m=6$ at $d=8,k=1$ is a leading coefficient and is **not** exceptional. At $d=8,k=0$ it is exceptional. [Mismatch](WeightTurn/Mismatch.lean) treats zero entries as well.

Let $L_d$ retain the entire exceptional sum at each derivative. The exact identities in [Defect](WeightTurn/Defect.lean) and [Erase](WeightTurn/Erase.lean) are
$$
 TRV-RtV=2T L_d RV,\qquad
 RV-(\operatorname{projectMap} R)V=L_d RV.
$$
The second identity uses covariance of the map on all lattices, so the old four-term average reduces to two terms. On a general label of stage $n$ its discrepancy from the average has coefficient in `polyDim (n - (2*k + 2))`. This controls degree. It makes no estimate on the change in a continuum correlation.

## 4. The ordered data need only agree on released rows

Fix the supplied map $R$. The identification used here is $R_{iN}V=(J_dV)_{iN}$ for pure $V$ on $s(d,i,N)$. Require
$$
 \forall d,\quad \forall^\infty i,\quad \forall^\infty N,\quad s(d,i,N).
$$
Both eventual quantifiers are at infinity, with the cutoff removed first. For each $d$ the supplied map provides the required bounds on $J_d$ there. [Active](WeightTurn/Active.lean) builds an auxiliary switched map only to apply the four-reflection identity locally. On the active lattices it agrees with $R$ on both $V$ and $tV$. The identity therefore holds there for the original map, even if the latter was made with completely different initial values.

For a complex subspace $A$ stable under $T$ and containing the eventually zero families, $2TF\in A$ iff $F\in A$ by $T^4=1$. This proves
$$
 (\forall V,\ TRV-RtV\in A)
 \quad\Longleftrightarrow\quad
 (\forall d,V,\ P_dV=V\ \Rightarrow\ L_dJ_dV\in A).
$$
Only finite sums on the input side are needed. On the output side no decomposition of a null family into null weights is assumed. In particular exceptional coefficients must be summed **before** testing nullity.

Take $A$ to be the eventual exterior kernel for [`active_exterior`](WeightTurn/Active.lean), or the separated one-slot radical for [`relative`](WeightTurn/Supply.lean). The first equivalence with tests on a list uses span. The sufficient implication for the second requires a stable spectator space containing the original projected inputs. It invokes the [separated product proof](../overlap_null_twist_20270101/NullTwist/Tests.lean), including the [actual support theorem](../overlap_lattice_links_20270101/). The normalization, masses, order and observable are unchanged.
