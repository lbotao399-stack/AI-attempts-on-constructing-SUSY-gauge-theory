# A finite component sum for every compact Lie group

A disconnected compact gauge group has two kinds of topological information in addition to its Lie algebra. Its components act on the connected group, and two commuting components need not have commuting representatives. We keep both in the periodic regulator. This note derives the exact sum, including its multiplicities, for the **pure** theory.

## 1. The extension and a local action

Write $H=G^0$ for the identity component of a compact Lie group $G$, and $F=G/H$, finite. Use the covering
$$
    \widetilde H=S_1\times\cdots\times S_l\times T^r
                         \longrightarrow H,\qquad \ker=\Gamma      \tag{1}
$$
of [Connected groups](connected_groups.md), using the actual connected center for the torus $T^r$. Choose representatives $r_f\in G$ with $r_1=1$ inducing a homomorphism
$$
              \alpha:F\longrightarrow\operatorname{Aut}(\widetilde H)
$$
by conjugation on $H$ and lift. Here is the precise meaning of this choice.

* Automorphisms of $H$ preserve the connected center and the derived group. They act on the first by lattice automorphisms and lift on the derived group to its simply connected cover. These give the action upstairs uniquely, hence preserve $\Gamma$. Inner automorphisms act trivially on the torus.
* Identify the isomorphic simple factors using fixed pinnings. On the simple product an automorphism is inner followed by permutations and pinned diagram automorphisms. For instance, after permuting ideals and matching a maximal torus and a positive system by inner conjugation, one matches the simple root vectors by the torus in the adjoint group. The remaining pinned action is determined by the diagram, with these actions composing exactly. On each component multiply a representative by an element of $H$ to remove the inner factor. The pinned part and the torus automorphism depend only on the component. This gives the stated homomorphism, allowing repeated outer actions or a kernel.
* The actual group law in these representatives has
$$
       r_f r_g=\omega(f,g)r_{fg},\qquad
       \omega(f,g)\in Z(H),\qquad
       \omega(f,g)\omega(fg,k)
                   =\alpha_f(\omega(g,k))\omega(f,gk).             \tag{2}
$$
The center assertion follows since the discrepancy acts trivially on $H$. The center of $H$ lifts into $Z(\widetilde H)$, since its lifts have commutators in a finite group on a connected domain. In (2) there need not be a choice with $\omega=1$.

Use the action of Connected groups on $H$, with the following finite symmetry choices. On each orbit of simple ideals use the same faithful chord, collars, bare coupling and marked prescription in matched bases, choosing invariant data under the finite diagram stabilizer. The direct sum of the orbit of a faithful representation is a faithful choice. Include the Chevalley conjugates in this choice. The torus metric can be made invariant by summing any positive integral quadratic form over the finite lattice action. Equivalently, take a faithful collection of circle characters closed under $F$ and sum the squares of their differentials. Use one weak torus coupling. Let $\widetilde W$ be the product of positive-type Wilson and convolution weights on the factors with these choices. Use the small caps of [Products](products.md) and [Central backgrounds](flux_blocks.md), tightened also for the real representation $\operatorname{Ad}G$ of [Regulator](regulator.md). Put
$$
          W(u)=
          \begin{cases}
             \displaystyle\sum_{\gamma\in\Gamma}
                           \widetilde W(\gamma\tilde u),&u\in H,\\
             0,&u\notin H .
          \end{cases}                                              \tag{3}
$$
Here $\tilde u$ is any lift of $u$. This is smooth and invariant under $G$ conjugation. It is positive type on $G$: the sum on $H$ projects onto the $\Gamma$-fixed part of the positive kernel upstairs, and on $G$ the Gram matrix splits into component blocks. One may multiply by any constant independent of the arguments; our partition count uses (3) as written. The vanishing on the other components is compatible with an identity collar on a disconnected group. No constraint on the holonomies around the torus is imposed.

Use normalized Haar links and the oriented adjoint massless half-overlap of Regulator with all four spin axes antiperiodic and even sides. The Lie metric and reference caps are invariant under $\alpha$. Actual hops in a Lie block can now be **orthogonal**, including determinant $-1$, and can permute simple ideals. Regulator (4) needs only their reality and orthogonality, so the empty spin polynomial is nonnegative and is positive on a neighborhood of the trivial links. The finite integral is normalized. Infinitesimal gauge and rigid ghosts act exactly as in [BV](bv.md) in local Lie coordinates, with the coupling operators constant on the component orbits. Finite component changes are still gauge symmetries, imposed by finite averaging, without additional Lie ghosts. The formulas on the weighted density apply also at a zero of the collar.

## 2. Commuting quadruples

Use a four-dimensional cubical torus with $V$ sites. Let
$$
          \mathfrak A_F=\operatorname{Hom}(\mathbb Z^4,F).
$$
Elements $a=(a_1,\ldots,a_4)$ are **ordered commuting quadruples**, not yet divided by conjugacy. The face test in (3) forces the component field to be flat. Gauge transformations equal to the identity at a chosen base vertex put it into a seam representative, with component $a_\mu$ on the seam in direction $\mu$ and the identity elsewhere. Indeed parallel transport trivializes the lifted flat covering lattice, and deck translations in the four directions act by the based holonomies. Based gauge transformations act freely on connected lattices and the holonomies classify their orbits. Thus the number of configurations for each $a$ is $|F|^{V-1}$. Let $I_a$ be the integral conditional on these seam components, using **probability** Haar in each coset. With $I_G$ the original unnormalized integral including all links,
$$
                I_G=|F|^{-3V-1}\sum_{a\in\mathfrak A_F} I_a .        \tag{4}
$$
This applies to gauge-invariant observables. For local labels in a contractible region one may first work in a parallel component frame on the region. To get the gauge-invariant value average their simultaneous $F$ representation. The same calculation then gives (4). Equivalently use component transport along paths within the region before making the invariant contraction. The connected group still acts at every site. In a fixed sector in its seam frame one can also keep the unsummed, $H$-invariant labels for cut inequalities. If using conjugacy classes of tuples in (4) include the orbit sizes $|F|/|C_F(a)|$.

## 3. An affine, twisted two-cochain

In the seam frame write a positive link as $U_e=h_e r_{a_e}$, using $h_e\in H$ and an arbitrary lift $v_e\in\widetilde H$ of $h_e$. Use the inverse group link on a backward edge. At the base corner of a positively oriented $\mu\nu$ plaquette, let $p,q$ be its first $\mu,\nu$ component links. On the opposite edges these components are again $p,q$. The component actions commute. Put
$$
 \begin{split}
     P_a(v)_{\mu\nu}(x)
       &=v_\mu(x)\,\alpha_p(v_\nu(x+\mu))\,
               \alpha_q(v_\mu(x+\nu))^{-1}\,v_\nu(x)^{-1},\\
     \Omega_{\mu\nu}(x)&\text{ any central lift of }\
                   r_p r_q r_p^{-1}r_q^{-1}
                   =\omega(p,q)\omega(q,p)^{-1}.
 \end{split}                                                       \tag{5}
$$
Choose the lift one off the double seams. $P_a(v)$ is the plaquette of the split semidirect-product links $v_e\alpha_{a_e}$. The physical plaquette equals the projection of $\Omega P_a(v)$ by multiplication in $G$. Spin sees the semidirect action directly, since the central correction acts trivially on the Lie algebra. The split links alone need not give the physical gauge weight.

Let $d_a$ be the ordinary abelian coboundary with transport by the component action, using face values at their base corners. For example on an abelian one-cochain it is exactly the first line of (5). This is cohomology with the finite-monodromy local coefficients, so $d_a^2=1$ in multiplicative notation. It can be verified on the universal cover in a parallel frame. The projected $\Omega$ is closed: apply the cube Bianchi identity to links $r_{a_e}$, whose plaquettes are central in $H$, transporting their values under $\alpha$. Therefore
$$
               \kappa_a=d_a\Omega\ \in Z^3_a(\Gamma).
$$
Every contributing choice of representatives in (3) satisfies
$$
    C=\Omega b,\qquad b\in C^2_a(\Gamma),\qquad
                      d_a b=\kappa_a^{-1}.                         \tag{6}
$$
Indeed on a cube the product of the six corrected plaquettes transported to a common corner in Bianchi order equals $d_a C$ by centrality upstairs and Bianchi for the split links. Each lies in the small cap, using its invariance under the component action. The product is in $\Gamma$ and the cap satisfies $K^6\cap\Gamma=\{1\}$, proving (6). The same argument works on the closed support for undivided derivatives with smooth caps. It also proves uniqueness of the contributing correction per face, since $K^{-1}K\cap\Gamma=\{1\}$.

If $[\kappa_a]\ne0$ in $H^3_a(\Gamma)$, the sector has no contribution. Otherwise the solutions of (6) modulo twisted coboundaries form a torsor $\mathfrak C_a$ over $H^2_a(\Gamma)$. The obstruction and the torsor are independent of the arbitrary lifts in (5): multiplying $\Omega$ by an element of $C^2_a(\Gamma)$ makes the inverse change in $b$. Changing a pinned representative $r_f$ multiplies it by a central element of $H$. Lift these changes along each edge. In (5) the resulting $\Omega$ changes by their twisted coboundary up to a $\Gamma$ correction, and $v$ changes inversely. Thus the intrinsic statement concerns the actual corrected plaquette and spin transport. The zero obstruction only permits a lift of the correction. It does not assert that every such lift has positive massless weight.

## 4. Multiplicities, including nontrivial actions on the kernel

For $[C]\in\mathfrak C_a$ use one representative in (6). Write $\widetilde I_{a,C}$ for the integral over independent probability Haar links $v$ with weight $\widetilde W(C P_a(v))$ on each face and the preceding spin polynomial. Relifting $v$ by a $\Gamma$ one-cochain multiplies $P_a(v)$ by its twisted coboundary. Labels must descend under this simultaneous change in the same manner as in Products. Haar invariance and expansion of (3) then give
$$
 \boxed{\displaystyle
    I_a=|B^2_a(\Gamma)|\sum_{[C]\in\mathfrak C_a}\widetilde I_{a,C},
       \qquad
    |B^2_a(\Gamma)|=|\Gamma|^{3V}
                         \frac{|H^0_a(\Gamma)|}{|H^1_a(\Gamma)|}.} \tag{7}
$$
Indeed $|B^2|=|C^1|/|Z^1|$, $|Z^1|=|H^1||B^1|$, $|B^1|=|C^0|/|H^0|$. A system of lifted independent links integrates a function of the projected links with their actual Haar law. There is no extra division by the number of lifts after averaging this way. For $a=1$ the factor in (7) is $|\Gamma|^{3V-3}$ and the torsor is $\Gamma^6$. A component with nontrivial action on $\Gamma$ can have a different multiplicity **relative to this one**. The relative factor is independent of the lattice size.

All groups and corrections in (7) can be computed on the torus with one vertex. For an abelian group $L$ with the indicated commuting actions, in additive notation use
$$
 \mathscr K^k(L)=\bigoplus_{i_1<\cdots<i_k}L,\qquad
    (dc)_{i_0\ldots i_k}
       =\sum_{\nu=0}^k(-1)^\nu
             (\alpha_{a_{i_\nu}}-1)c_{i_0\ldots\widehat{i_\nu}\ldots i_k}.
                                                                    \tag{8}
$$
Indeed the lifted cell boundary uses the translate of each front face minus the back face, before applying the cochain. Subdividing each circle and using the seam representatives identifies the cellular cohomology with that on the fine lattice. More directly each coarse value lifts to the corresponding seam cells only, constant in the other directions, with the twisted differential supported on the next intersections. The projection integrates on subdivided coordinate cells in a parallel frame, and the cellular prism contraction on each subdivided interval is equivariant on translates. Tensoring these chain homotopies gives inverse cohomology maps. Use the commutator lifts of $a_\mu,a_\nu$ in (8) to compute $\kappa_a$ on this complex. The count is therefore finite on a fixed datum of $G$, including the number of terms surviving the obstruction test.

For a finite gauge group alone, $\widetilde H=1$, $\Gamma=1$. The model has partition function $|G|^{-3V-1}|\operatorname{Hom}(\mathbb Z^4,G)|$ and the trivial local vacuum sector. The adjoint algebra is zero in this case. The global holonomies have not been suppressed.

## 5. Examples and computation

**An obstruction.** Take $H=SU(4)/\{1,-1\}$ with central element $\bar i$ represented by $i1_4$. Form
$$
 G=\left((H\times Q_8)/\langle(\bar i,-1)\rangle\right)
                                \rtimes \mathbb Z_2
$$
where the last factor acts by complex conjugation on $H$ and fixes the quaternion group $Q_8$. This is well defined since $\bar i=\overline{-i}$ in $H$, where the bar on $i$ and $-i$ denotes the quotient class. The identity component is $H$. The components form $\mathbb Z_2^3$. Choose quaternion generators on axes 1 and 2, conjugation on axis 3, and the identity on axis 4. The commutator on $12$ is $\bar i$ and all others are one. One may use a pinned variant of conjugation by multiplying that representative by an element of $H$, which commutes with both quaternion factors. On the covering center of order four write $\Omega_{12}=1$ additively and $\alpha_3=-1$. Then $(d_a\Omega)_{123}=-2$ modulo four. This represents the nonzero element of $\Gamma=\mathbb Z_2$, on which all actions are trivial. The differential (8) on $\Gamma$ vanishes. Thus **no** correction exists, though the four components commute.

**Changing multiplicity.** For $PSU(3)\rtimes\mathbb Z_2$ with conjugation, $\Gamma=\mathbb Z_3$ and one conjugating generator gives $\alpha_1-1=-2$, a unit on $\Gamma$. The contraction by that axis divided by $-2$ is a contracting homotopy in (8). All cohomology groups are trivial. The multiplicity in (7) relative to one class at $a=1$ is $27$. The number of classes has dropped from $3^6$ to one.

**An extension with purely central action.** For $G=(SU(2)\times Q_8)/\langle(-1,-1)\rangle$ the identity component is simply connected, and all pinned actions are trivial. Two independent nonzero quaternion components impose the plaquette correction $-1$ on their crossing, with $\Gamma=1$. This sector is a center-flux sector of a connected **cover**, present because of the original disconnected group law. Replacing $G$ by $SU(2)\times(\mathbb Z_2)^2$ removes this correction.

For the general finite abelian kernel use [component_data.py](component_data.py). In cyclic coordinates let $D_k$ be the diagonal matrix of the orders repeated over $k$-cells and let $A_k$ be the integer lift of (8). The cycle lattice in $\mathbb Z^{\dim D_k}$ consists of the projections onto the first block of
$$
          [A_k\ \ -D_{k+1}]\binom{x}{y}=0 .
$$
The projection is injective on this kernel because $D_{k+1}$ has no null vector. The integral Smith decomposition gives both a basis $K$ of that projected lattice and an inhomogeneous solution test for (6). The quotient by boundaries is presented in this basis by $K^{-1}[A_{k-1}\ D_k]$, an integral matrix. A second Smith decomposition gives the cyclic orders and representatives. The description concerns the finite cell complex of a torus. Enumeration of all its representatives is optional.

```sh
python3 -IB component_data.py 2 --obstruction 1 0 0 0
python3 -IB component_data.py 3 --actions -1 1 1 1
python3 -IB component_data.py 4 --actions -1 1 1 1 --show 3
```

[The checks](check_component_data.py) include direct cochain enumeration, extensions with the two signs in the quaternion group, and nondiagonal actions on products of cyclic groups.
