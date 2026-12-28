# The adjoint index with permutations, outer automorphisms and center flux

Here is an extension of [Center (2)](center.md) to the actual component sectors of [Component sum](component_sum.md). It also gives a finite computation of the residue needed for the occupied projections. All results in this note are independent of the long-distance analysis.

## 1. Formula on the base torus

Fix a commuting tuple $a$ and one allowed correction $C$ in Component sum (6). On the semisimple factors use the **full** center, even when $\Gamma$ projects into a proper subgroup. One can separate different Lie types. In one type write $S$ for the pinned simply connected group, and let $\mathcal O$ be **one orbit of the four holonomies** on the copies of $S$. Set $m=2h^\vee(S)$. Products below are over $\mathcal O$. Use the $\mathbb Z^4$ action $A$ by their permutations and diagram actions, in the transport convention of Component sum (8). Write
$$
          0\longrightarrow Q^\vee\longrightarrow P^\vee
                              \longrightarrow Z\longrightarrow0     \tag{1}
$$
for the products of coroot lattices, coweight lattices and centers. Let $c\in Z^2_A(Z)$ be the restriction of the actual $C$, written in the one-cell complex of (8). This is the projection of the **closed correction**, including commutators of the representatives. Take the basic inner product on each Cartan as in Center (1) and write $B$ for their sum. Put $\Pi_A$ equal to projection onto the common invariant subspace, by averaging the finite image of $A$.

**Theorem.** Pick a closed coweight cochain $\lambda$ lifting $c$, and put $y_{ij}=\Pi_A\lambda_{ij}$. Such a lift always exists. Define
$$
       P_A(c)=B(y_{12},y_{34})-B(y_{13},y_{24})+B(y_{14},y_{23})
                                                   \pmod1 .          \tag{2}
$$
The value is independent of the lift and of the representative of the twisted class. For the half-overlap on this orbit, at every supported link array with the caps below,
$$
    \boxed{\displaystyle
      2|\mathcal O|\dim S\,V-\operatorname{rank}\Pi_{\rm occ}
        =\nu_{\mathcal O}\equiv -m P_A(c)\pmod m .}                 \tag{3}
$$
Here $V$ is the number of base lattice sites, $\Pi_{\rm occ}=(1+\operatorname{sign}H_{\mathcal O})/2$ uses the adjoint Wilson kernel and the original spin line, and we use the orientation of [Common index](common_index.md). The right side represents an **even integer** modulo $m$. In particular the generator with angle $2\pi/m$ on this orbit of gluinos has phase $\exp(-2\pi i P_A(c))$ on the saturated source law. A nontrivial phase implies a zero empty massless coefficient, with no conclusion that all its marked words vanish. A rotation on the whole group uses the same angle on copies identified by the full component symmetry, so multiply the phases on the relevant orbits. There is no torus contribution to this index for a pure adjoint.

For the caps take the connected small neighborhoods of [Center section 1](center.md) on each lifted corrected face, including the simultaneous logarithm and disk-lift requirements for the map to the adjoint group. They may be decreased by a fixed amount depending on the finite products. This also treats any admitted hybrid with the same correction. A small cap for a faithful representation of a quotient alone, without control of the lifted faces, is insufficient for identifying $c$.

## 2. Why the lift exists

The commuting actions permute the simple coroots in the product. Hence $Q^\vee$ is a sum of permutation lattices. Each transitive summand is the integral local system of the sheets of a finite cover of the torus. Cellular cochains with these coefficients are exactly the ordinary integral cochains of the cover: record one value on each lifted cell, and the boundary on a lifted edge changes sheet by the specified permutation. The connected cover corresponds to a full-rank sublattice of $\mathbb Z^4$, so is itself a four-torus. Thus $H^3_A(Q^\vee)$ is torsion free. The connecting class of the finite group $H^2_A(Z)$ in it vanishes.

In cochain terms choose **any** coweight lifts $w_{ij}$. Then $dw$ is in the coroot lattice and exact over the rationals. It is exact over the integers by the preceding paragraph. Solve $dq=dw$ in coroot coordinates and put $\lambda=w-q$. This argument uses the full simply connected center after the obstruction of Component sum has been dealt with. It does not show that the earlier obstruction in $H^3_a(\Gamma)$ vanishes. For example the conjugation on $\mathbb Z_4$ in the quaternion example there lifts to a permutation of three simple coroots, but the intermediate kernel is $\mathbb Z_2$.

Over the reals the one-cell differential splits by the joint characters of $A$. It is zero on the fixed subspace. Every other character complex contracts by insertion on an axis divided by the corresponding nonzero eigenvalue of $A_i-1$. Therefore $y$ in (2) represents the real class of $\lambda$. It is also the constant harmonic representative on the unit smooth torus in a parallel frame. In coordinates $\Pi_A$ just replaces entries by their mean on each orbit of the simple coroots, since the finite action is orthogonal for $B$.

## 3. A smooth reference and the comparison

Use the structure group
$$
          (S_{\rm ad})^{\mathcal O}\rtimes D,\qquad
          D=\operatorname{im} A
$$
where in this formula $D$ records the actual pinned Lie actions, including permutations. This group acts faithfully and orthogonally on the real sum of the adjoint spaces. An element in its kernel has a pinned automorphism equal to an inner automorphism, hence trivial pinned permutation and diagram and then trivial adjoint group element. The corresponding finite cover of structure groups uses $S^{\mathcal O}$ with kernel $Z$ carrying its $A$ action. The lattice links from (5) of Component sum give the indicated adjoint group transports with $D$ holonomy. By Common index the lattice integer is the integral of $\operatorname{tr}_{\rm ad}(F\wedge F)/(8\pi^2)$ on a smooth bundle with these transports. The cubical extension works also on disconnected groups by identifying each slab by its longitudinal isomorphism. On a face the disk lift divided by the product of the chosen edge lifts is $C$ in the frame at its base point, by the same chord and logarithm estimate as in Center. Hence the obstruction to lifting the bundle with fixed $D$ data to $S^{\mathcal O}\rtimes D$ is $[c]$.

Use a reference with structure group the adjoint maximal torus extended by $D$. Its Lie lattice in the $2\pi i$ convention is $P^\vee$. With the flat $D$ system fixed, the torus transition functions in parallel frames are twisted one-cocycles. Their additive lifts on a good cover have a twisted lattice coboundary, giving a class in $H^2_A(P^\vee)$. Every class occurs because a cocycle in the sheaf of smooth real sections of the flat Cartan bundle contracts in positive Čech degree by a partition of unity. This is the exponential sequence with those coefficients. Choose the sign so that the disk lift divided by the edge product reduces to $c$ as in Center. Equivalently the period of the curvature divided by $2\pi i$ represents $\lambda$ with the edge orientation used there. Local potentials with the required transition differences exist by the same partition of unity. Their curvature represents the real image of $\lambda$, by Stokes on the overlaps. One can change these potentials by a global twisted one-form to make the curvature
$$
              2\pi i\sum_{i<j} y_{ij}\,dt_i\wedge dt_j
$$
on unit-period coordinates. Indeed a closed twisted form with zero class is exact, also seen by pulling back to the finite trivializing torus and averaging a primitive. Reduction of the lattice transitions modulo $Q^\vee$ is precisely the obstruction for the reference. Its characteristic number in the adjoint sum is $-m$ times the unrounded expression in (2). In particular there is no extra multiplicity from passing to a trivializing cover.

For completeness, compare two bundles over the specified flat $D$ system. Their identification inducing the given one on $D$ extends over the one-skeleton by connectedness of the remaining fiber. On the two-cells the discrepancies are loops in the connected adjoint product, measured by $\pi_1=Z$ with transport $A$. The relative discrepancy is the difference of the two obstruction cochains just described. Changing the identification on the one-cells by loops adds a twisted coboundary. Equal classes thus give an identification on the two-skeleton. It extends over the three-skeleton by $\pi_2 S=0$, as proved in Center section 2. Use the single four-cell CW structure on the base and remove a small interior ball. The remaining identification extends by retraction. The difference of the characteristic numbers is the number on the sphere obtained by gluing the two balls, since one may change the connections to agree off the balls and on a collar. The trace transgression uses the sum $B$, invariant also under $D$. The clutch over $S^3$ lies in the connected product in compatible frames and lifts to $S^{\mathcal O}$. Each basic clutch number is integral by Center (4), and the adjoint trace multiplies the sum by $m$. This proves (3) as well as independence in (2). An adjoint with real color has quaternionic occupied and chiral subspaces, giving the evenness. Alternatively the possible residues follow explicitly below.

## 4. Description on the permutation cover

One can check (2) without projecting a high-rank lattice. Pick one factor in $\mathcal O$ and take the connected cover for its stabilizer in $\mathbb Z^4$. Its degree is $|\mathcal O|$. Restrict to this factor there. The integral of the single-factor trace on the cover equals the integral of the whole orbit trace downstairs, by summing over the sheets of one base domain. Use a positively oriented integral basis of the stabilizer lattice. The remaining holonomies are commuting diagram actions on $S$. Their image is cyclic, since a simple diagram group is trivial, of order two or $S_3$. In the nontrivial case the image has prime order two or three. Choose the first basis element mapping to a generator $\delta$, subtract its multiples from the other elements, and preserve the orientation by a sign if needed.

In this basis the six twisted fluxes of the single center $Z_S$ live in
$$
      Z_S/(\delta-1)Z_S\quad(12,13,14),\qquad
      Z_S^\delta\quad(23,24,34).                                   \tag{4}
$$
Indeed the only nonzero incidence is $\delta-1$ from cells not using 1 to cells using 1. The expression is now the ordinary pairing of [Center](center.md) between these two triples with signs $+,-,+$ and complementary planes. To prove it, use a closed coweight lift in these coordinates. The last three coweights are invariant. Pairing them against an invariant projection on the first three is the same as pairing them against the original lifts. This passes to the center by integrality on a coroot paired with a coweight. Changing a mixed representative by $(\delta-1)z$ also gives zero modulo one. In particular for $\delta=1$ use the full ordinary formula. For $\delta\ne1$ the possibilities are

| Type | Diagram action | Mixed and transverse groups | Nonzero pairing in turns |
|---|---|---|---|
| $A_{N-1}$, even $N\ge4$ | reversal | both $\mathbb Z_2$ | $1/2$ |
| $A_{N-1}$, odd $N$ | reversal | trivial | none |
| $D_n$, $n\ge4$ | transposition | both $\mathbb Z_2$ | $1/2$ |
| $D_4$ | triality of order three | trivial | none |
| $E_6$ | reflection | trivial | none |

For $A$ the action is inversion and the nonzero transverse element when present is $N/2$ in $\mathbb Z_N$. For $D$ take the transposition interchanging spin nodes. The fixed generator is the vector and a mixed generator is a spin class. Their pairing is $1/2$ also for odd $n$. The other transpositions of $D_4$ are conjugate. Triality cycles the three nonzero classes. The reflection of $E_6$ inverts $\mathbb Z_3$. This proves the table, using the pairings of Center section 3. Every occurrence of $1/2$ for a nontrivial diagram has even $h^\vee$.

To pull back the flux cochain on oblique axes one must include the translations of the elementary plaquettes. Here is an explicit rule. In the commutative group ring of $\mathbb Z^4$ represent a path for $v\in\mathbb Z^4$ by $\sum_i L_i(v)e_i$. For a step along $+i$ from $x$ add $t^x$ to $L_i$. For a step along $-i$ from $x$ subtract $t^{x-e_i}$. Then $\sum_i L_i(v)(t_i-1)=t^v-1$. On the cell for two basis vectors $v,w$ use
$$
          \sum_{i<j}
             \big[L_i(v)L_j(w)-L_j(v)L_i(w)\big](A)c_{ij},          \tag{5}
$$
then read the chosen factor. This is the grid of elementary plaquettes swept by the two paths. Its boundary follows from the displayed path identity, and the higher exterior powers commute with the cellular boundary for the same reason. This computes the induced map on cohomology: in the universal cover the maps on vertices agree with the linear cover map, and differences on higher cells are filled successively in the contractible target, equivariantly on translates. No division by the degree of the cover is made in (5).

## 5. Two computations

Run [component_index.py](component_index.py) with center numbers from [lie_data.py](lie_data.py). The action arguments permute all simple coroot entries, taking columns to the indicated order. A dash gives the identity. For a conjugation twist of $SU(4)$ and an exchange of two $SU(2)$ factors use

```sh
python3 -IB component_index.py A3 --actions 2,1,0 - - - --flux 1 0 0 0 0 2
python3 -IB component_index.py A1 --copies 2 --actions 1,0 - - - --flux 1,0 0,0 0,0 0,0 0,0 1,1
```

In the first example the answer is $4\bmod 8$. In the second the invariant lifts in simple coroot coordinates are $(1/4,1/4)$ and $(1/2,1/2)$ on the two indicated planes, and the answer is $2\bmod4$. Both examples use a full center background, as allowed for the corresponding adjoint group extended by the indicated automorphism. Other global forms and extensions must first use Component sum (6). [The checks](check_component_index.py) compare the projection method with (4)–(5) on oblique permutation covers, change the representatives by coboundaries, and test the diagram table.
