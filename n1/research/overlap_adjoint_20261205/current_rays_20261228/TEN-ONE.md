# Exclusion at ten odd letters and one even letter

Work with [Rays](RAYS.md) and [Neighbors](NEIGHBORS.md), at the level of the first polynomial differential only. We prove
$$
                       H^{10}_1(\delta;26) =0.                    \tag{U1}
$$
The cohomology is taken on color invariants. We show the entire central derivative weight vanishes. This suffices since every irreducible representation at this even total order contains the central weight. This argument includes nonconstant even jets and proves no equality between the first differential and an interacting differential.

## 1. Which harmonic columns can occur

In the dual current complex retain the one even letter as a distinguished copy of the adjoint at an index $B\ge(0,0)$, componentwise. Its merger with an odd letter at $A$ gives the adjoint bracket at $A+B$. Equivalently use an abelian ideal of distinguished currents with this module action and exactly one ideal factor in the exterior complex, ordered last. The boundary sign then agrees with the transposed derivation by moving this last factor back to the end.

Use (Z2) of Neighbors, keeping $d_0$ only on the ordinary current rays. Use *all* other mergers in the perturbation, including those acting on the distinguished letter. Finiteness still follows using the sum of Euclidean norms of the ordinary letters alone. The transferred columns at central derivative pair $(13,13)$ are indexed by
$$
     B+\sum_R T_{s_R}R=(13,13),\quad
     \sum_R s_R=10,\quad |B|\le2,\quad T_s=s(s+1)/2,              \tag{U2}
$$
with $R$ primitive and the last bound from Rays. The color space is the invariant part of $\bigotimes_R V_{s_R}\otimes V_1$. There are 32 configurations and 1485 dimensions. Each configuration below is one block of columns in that space.

In the transferred boundary, $B$ can only increase componentwise. Every hinge weight
$$
     |\det(L,B)|+\sum_R T_{s_R}|\det(L,R)|                         \tag{U3}
$$
can only decrease. Indeed the corresponding weight on ordinary monomials is additive on each ray and subadditive under a merger, including a merger with the distinguished letter. In the finite test we use only primitive $L$ with both components at most eight. Omitting other necessary inequalities only increases the list of possible contributors.

We use two kinds of rows. The first is (Z3) on consecutive occupied rays of determinant one in absolute value with spins $p,1$, keeping $B$ fixed. The second uses a ray $R$ of spin $p$ with $\det(R,B)=0$. Replace its spin by $p-1$ and $B$ by $B+pR$. In this second case the hinges for **all** directions stay equal, so no ordinary merger across rays is possible. Only the distinguished letter absorbs letters on $R$, since its final index is on this ray and all mergers must preserve every hinge. The local transfer is precisely the single mixed-letter transfer of Neighbors §2 with $Y_n$ at $B+nR$. The same argument works at $B=0$. The distinguished letter cannot be split by the ray homotopy.

Thus whenever a selected row has just one possible remaining contributor by the necessary inequalities, that contributor must have zero spin-$p$ projection on the indicated pair. This remains true as more configurations are eliminated. We make every comparison with all configurations still present, even if their distinguished indices differ.

## 2. The finite color tests

The accompanying [elimination](ray_ten_one.py) enumerates (U2), with rays ordered by increasing second-coordinate fraction. This fraction is used only for sorting distinct small rationals, whose pairwise gaps are at least $1/26^2$. In the enumeration the minimum remaining cost sums the smallest available costs $n|R|$. For $k$ remaining letters it suffices to include the first $k$ available rays by order and $n\le k$. Any later ray has cost at least each of those first costs. This proves the pruning is exhaustive.

For the color matrices realize spin $s_i$ as binary forms of degree $d_i=2s_i$. Use the noncrossing bracket basis of invariants. Explicitly, at slot $i$ use $l$ of its endpoints to close the most recently opened endpoints and open $d_i-l$ new ones. At the end require empty stack. After dehomogenizing let the bracket from slot $a$ to slot $b>a$ be $z_b-z_a$. Taking the second term of larger index as leading in each bracket gives the monomial with exponents the counts of closures. These counts determine the diagram, hence independence. The stack lengths are precisely twice the intermediate spins in the Clebsch–Gordan rule since the new length is the old length plus $d_i-2l$ with $0\le l\le\min(d_i,\text{old length})$. Thus the basis has the full dimension.

The indicated color map on slots $i,j$ is the first transvectant. In affine coordinates it is
$$
         (d_i\partial_{z_j}-d_j\partial_{z_i})f\big|_{z_j=z_i}.
$$
It selects the required spin since one slot has spin one. We evaluate at distinct field elements except for this equality. With two or more factors of the collapsed bracket the result is zero, with one the factor is replaced by $\pm(d_i+d_j)$, and with none the logarithmic derivative gives the sum of reciprocals implemented in the script. The sample values are deterministic. The only rank conclusion used is full column rank over the prime $1000003$, which gives a nonzero integer minor in characteristic zero. The largest unreduced signed products fit in 64 bits, since the matrix operations multiply reduced field elements, the reciprocal sum before reduction has fewer than 24 terms with factors at most 20, and all final polynomial products reduce after each multiplication.

Repeatedly remove a configuration when these necessary projections have joint zero kernel. The [output](ray_ten_one.txt) gives the full indexed list, tests and deletion order. Exactly four indexed configurations require the additional cone arguments below. The script checks their spectator conditions and available individual projections before using each conclusion. The deletion of these four relies on §§3–4.

## 3. Six-letter cones

At the selected stages project the boundary equation onto $B=0$ and the displayed exterior spectators. A maximal pure axis occupancy cannot be attained by a merger from a smaller one. Preserving it forbids merging its letters with any other direction. After that, when an extra exterior ray is specified, every remaining ray lies on its inner side or equals that ray, and the extra ray occurs at most once. To preserve it, that single letter must have been present and stay untouched. All other occupied rays for the contributing configurations lie in the closed cone from the diagonal to the other axis. These claims are finite comparisons checked in the function `block`. In particular the argument does not assume that all possible configurations have the indicated spectators.

The cone is unimodular. Use its axis and diagonal as integral coordinates. The ordinary ray homotopy on the whole tensor product restricts to the ray homotopy in the cone with the exterior spectators left harmonic. All cone mergers and all ray splits stay in the cone. Taking all output configurations there, the boundary equation now says the joint six-letter input is closed under the cone transfer. The next higher odd degree in that cone has no harmonic configurations, since $c(7)=14$ and the coordinate sums are 12 or 13. Thus absence of a spin in the local homology forces *each* component of the joint input to have zero projection on that spin. No choice of a representative modulo incoming cone boundaries is involved.

Here are the required cone homology vanishings. The multiplicity dimension and adjacent ranks in the ordinary complex at length six are as follows.

| cone pair | color spin | dimension | outgoing | incoming |
|---|---:|---:|---:|---:|
|10,3|5|58|40|18|
|10,3|3|672|451|221|
|8,4|5|53|38|15|
|8,4|3|604|421|183|
|8,4|1|1013|697|316|
|7,5|5|74|49|25|
|7,5|3|814|547|267|
|7,5|1|1339|895|444|

For reproducibility the [integer rank script](ray_local_packed.py) and [receipt](ray_local_packed.txt) use the ordered exterior basis with indices $(a,b,u)$, $(a,b)\ne0$ and color weights $u-1$ for $0\le u\le2$. The bracket coefficient is $v-u$ at color index $u+v-1$, by the first transvectant with a choice of common sign. Lowering replaces $u$ by $u-1$ with coefficient $u$. For color spin $s\ge0$, quotient weight $s$ by the image of lowering $F$ from weight $s+1$, in every length. This is the multiplicity complex by complete reducibility. If $C_k(s)$ denotes a weight space, the boundary rank there is
$$
         \operatorname{rank}[\partial_k(s),F_{k-1}(s+1)]-
                              \dim C_{k-1}(s+1) .
$$
Thus modular ranks of these concatenated matrices give lower bounds directly. The two bounds exhaust the dimension in every line. No subtraction of separate homology upper bounds is used. The packed computation uses arithmetic modulo 127 with 16-bit lanes. Each unreduced lane is at most $126+126^2=16002$, so there is no carry between lanes. Folding the high bits at bit seven gives at most 251 and the conditional subtraction reduces into $[0,126]$. The script tests the entire lane range. A separate ordinary sparse implementation at prime $1000003$ is [here](ray_local_spin.py).

## 4. Removing the four configurations

Write $X=(1,0),Y=(0,1),D=(1,1)$, and use two-digit indices for the other rays. Superscripts indicate occupancy, and all four distinguished indices are zero. In the following, $J_A$ denotes the color angular momentum on a factor or group $A$, with square $s(s+1)$ in spin $s$. Write $b$ for the distinguished spin one.

* **15.** The configuration is $X^4 D^2 Y^4$. Keep the four letters on $Y$ and $b$ as spectators. The cone pair is $(10,3)$, and the joint columns are 13 and 15. Spectator spin can only be $3,4,5$. The odd values vanish in the cone. The projection on spin four of $Y^4,b$ vanishes by the individual row in §1. Hence the column is zero.
* **11.** The configuration is $X^3\,31\,D^2\,13\,Y^3$. Write $L=(X^3,31)$ and $R=(13,Y^3)$. Both have only spins two or four by the individual rows. Keep $R,b$ as spectators, giving cone pair $(8,4)$ and joint columns 6 and 11. Keep $L,b$ on the reflected cone, giving columns 7 and 11. Only even total spins are possible in each spectator group by §3 and the maximum spin five. Coupling an even spin $s=2,4$ to spin one thus has to give $s$. Hence $J_R\cdot J_b=J_L\cdot J_b=-1$ on this coefficient. Total color invariance gives $J_{D^2}\cdot J_b=0$. But its eigenvalues for spins two and one are $-3,-1,2$, excluding zero.
* **9 and 10.** The first configuration is $X^3\,21\,D^2\,23\,Y^3$, and the second is its reflection. Keep $L=(X^3,21)$ and $b$, or their reflection, as spectators. The pair $(7,5)$ has joint columns 3,4,9 or 1,2,10. The individual rows exclude spin three in both $(X^3,21)$ and $(X^3,b)$. The total spectator spin must be even by the cone result. In each fixed total sector $s=2,4$ both intermediate spins must therefore be $s$, since coupling to the remaining spin-one factor changes spin by at most one. It follows that $J_L\cdot J_b=-1$, while $J_{X^3}\cdot J_b=-4$ at $s=2$ or $3$ at $s=4$. Subtracting gives $J_{21}\cdot J_b=3$ or $-4$, both outside its spectrum $\{-2,-1,1\}$. These intermediate operators preserve total spectator spin, so the argument applies separately in both sectors.

After the indicated stages §2 eliminates every other configuration. This proves (U1). The pure odd sector of order 28 is treated in [Ten ordinary currents](TEN-ZERO.md).
