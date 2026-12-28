# Reflection across a temporal component

Here we keep the **actual group multiplication** in [Component sum](component_sum.md). The positivity is a matrix inequality indexed by the finite centralizer of the spatial components. In particular no character decomposition of a nonabelian component group into one-dimensional characters is assumed.

## 1. A cut inequality in the original cosets

Write $F=G/H$ with $H=G^0$. Put the spatial components $\boldsymbol b=(b_1,b_2,b_3)$ on the same spatial seams on every time slice. They commute in $F$. Let $L=C_F(\boldsymbol b)$ and denote by $\widehat L$ its inverse image in $G$. Use positive times $1,\ldots,P$ and nonpositive times $1-P,\ldots,0$, $P\ge2$, with reflection $t\mapsto1-t$. Put the temporal component and the thermal minus on the exit between $P$ and $1-P$. The temporal entry from 0 to 1 has component one. Orient positive links to transport the column at the forward site to the row at the initial site. To make the order of representations explicit, index the following kernels by the **inverse** temporal component:
$$
      M_f(X,Y)=\widetilde I_{(\boldsymbol b,f^{-1})}
                                     ((\mathcal R X)Y),\quad f\in L .       \tag{1}
$$
Here $\widetilde I$ means the comparison integral on the original component cosets, with the folded gauge weights, before division. Use probability Haar on the cosets, precisely as in Component sum (4). For the spin part use [Positive products](simple_positive.md) section 2 with the real adjoint hoppings on the semisimple summand. Allow one nonnegative heat time and one real mass per $F$ orbit of simple factors. We may omit the torus spin summand throughout this finite calculation. The torus boson is included in the gauge weight. For (1) use $H$-gauge-invariant words in the positive half with bounded link coefficients and no crossing reads. They may carry external indices for the residual finite symmetry in the common component frame. The same $X,Y$ must be used for all $f$ at fixed $\boldsymbol b$.

**Finite assertion.** At each order of the layer approximation there are vectors $v_X$ and a unitary representation $D$ of $L$ such that
$$
            M_f(X,Y)=\lim_{\text{layers}\to\infty}
                                  \langle v_X,D(f)v_Y\rangle .            \tag{2}
$$
The inner product is linear in the second entry. Equivalently the kernel $M_{g^{-1}h}(X,Y)$ is positive semidefinite in $(g,X),(h,Y)$. In particular
$$
 \begin{split}
        |M_f(X,Y)|^2 &\le M_1(X,X)\,M_1(Y,Y),\\
        \frac1{|L|}\sum_{f\in L}M_f(X,X)&\ge0 .
 \end{split}                                                          \tag{3}
$$
For a unitary representation $\rho$ on a finite-dimensional space, $|L|^{-1}\sum_f M_f\otimes\overline{\rho(f)}$ is a positive matrix of forms. Indeed the average of $D\otimes\bar\rho$ projects orthogonally onto its invariant vectors. This includes the second line of (3). All these assertions apply to any subgroup of $L$ as well.

## 2. Boundary variables and orientations

Condition on the crossing links. Set the entry links to 1 and the exit links to $g^{-1}$, with $g\in\widehat L$ projecting to $f$. This uses only $H$ gauges on the two distinct negative rows. At the entry, the inverse of the given link is in $H$. At the exit, mapping its right endpoint by $g$ times the given link uses an element of $H$. Make those changes throughout the other links and the spin vectors. The other cosets keep their Haar laws, since each variable has only changed by fixed left and right translations in $H$. The paired initial state, mass term and filled bra are invariant as in Positive products. The word is $H$ invariant. Thus the conditioned value no longer depends on the original crossing links, which integrate to one. This does not fix any Wilson loop.

Let $u$ be a reflected negative tangential link at the exit and $v$ its positive counterpart. Both lie in the same coset of $H$. Up to cyclic conjugation or inversion the plaquette weight at that face is
$$
              W(g^{-1}u g v^{-1})=W(u^{-1}g v g^{-1}).
$$
The equality follows by inversion and conjugation, since $W$ is real, invariant under inversion and central on $G$. On the Hilbert span of the symbols $k(u)$ with kernel
$\langle k(u),k(v)\rangle=W(u^{-1}v)$ use
$$
        D_{\rm g}(g)k(v)=k(g v g^{-1}).                              \tag{4}
$$
This is well defined and unitary by Component sum section 1, since $f$ centralizes the component of $v$. It includes the commutator correction of noncommuting lifts. At the entry use the same kernel with identity action. At a general positive boundary row an $H$ gauge $h=(h_x)$ acts on that row's link kernel by $k(v_{xy})\mapsto k(h_x v_{xy}h_y^{-1})$, again unitarily. The tensor product over the row carries this action simultaneously on all links and (4) acts by conjugation on these gauges.

For the spin channels use the precise convention of [Plane (4)–(5)](../overlap_gram_plane_dec25.md). Set $R=\gamma_4\Gamma$, $v_{0j}=(1-\gamma_4)e_j/2$, $v_{1j}=(1+\gamma_4)e_j/2$, using a full spin-color basis on each crossing row. In rows negative, columns positive the entry block is $-\Gamma(1-\gamma_4)/2$. The backward hop on exit has block
$$
          +\Gamma\,(1+\gamma_4)/2\ \otimes\operatorname{Ad}_{\rm ss}(g).
                                                                    \tag{5}
$$
Here $\operatorname{Ad}_{\rm ss}$ is the orthogonal action on the real semisimple Lie algebra. Indeed the backward shift uses the adjoint action of the inverse of $g^{-1}$ and the additional AP sign. The reverse block is the Hermitian adjoint. In (5) the color map is the genuine group action, including the permutation of equal factors.

For a channel $a(v)$ or $a^\dagger(v)$, with $a^\dagger$ linear in the vector, multiply
$$
         [Y,Z]_q=i^q(\Theta_p Y) Z
$$
of Plane by the matrix entry $\operatorname{Ad}_{\rm ss}(g)_{ij}$ in the **reflected** color index $i$ and the positive color index $j$, keeping the same spin-basis index on the two sides. Summing the two channel types gives the term
$-a^\dagger(Rv_{1i})a(v_{1j})-a^\dagger(v_{1j})a(Rv_{1i})$
in this notation. This is (5) and its adjoint since $R(1+\gamma_4)/2=-\Gamma(1+\gamma_4)/2$ and the color matrix is real. The entry uses the identity. An orbit heat coefficient is split into its square roots on the two sides. It commutes with the action. The layer choice of identity or a single channel is therefore a direct sum of a trivial and orthogonal representations, tensoring over the layers. Equivalently the channel coordinates with no spin projection kernel removed can all be used, since the projection is on spin only. The exterior sign rule
$[Y,Z]_q[Y',Z']_{q'}=[YY',ZZ']_{(q+q')\bmod2}$
and the paired onsite factorization of Plane section 3 still hold. In particular the odd half-words couple through an odd total number of channels, with the **same** positive inner product structure.

Use (4) and the spin channel actions together at the exit, identity at the entry. After integrating the two interiors separately we obtain vectors $v_X$ and a unitary $\widehat D(g)$ on the boundary spaces, with (2) at this order using $\widehat D(g)$. The half vectors at this stage depend on the spatial components alone. For clarity, changing a positive exit vertex by $h$ rotates its channel coefficient column by $\operatorname{Ad}_{\rm ss}(h)$: conjugating the Fock matrix element back replaces the fixed basis vector $e_j$ by $\operatorname{Ad}_{\rm ss}(h)^{-1}e_j$, whose coefficient at $e_i$ is $\operatorname{Ad}_{\rm ss}(h)_{ji}$. This agrees with the row action in (5). The interior gauge change preserves all interior weights, words, cosets and integration laws. The full half vector is therefore invariant under the independent positive boundary $H$ gauges, on the product of its gauge and channel spaces.

## 3. Why the temporal action is a representation of the quotient

The subspace fixed by the boundary gauges is preserved by $\widehat D(g)$, by normality of $H$. On it $\widehat D(h)$ is the identity for $h\in H$, since this is just the **constant** gauge on the exit boundary. It follows that the restricted action factors through $\widehat L/H=L$. In particular, with the representatives of Component sum (2),
$$
               \widehat D(r_f)\widehat D(r_l)
                     =\widehat D(\omega(f,l))\widehat D(r_{fl})
                     =\widehat D(r_{fl})
$$
there. In the first equality $r_f,r_l\in\widehat L$ and $f,l$ can be noncommuting. Dropping $\omega$ in the *link multiplication* would be unjustified. It disappears in this equality through the gauge constraint on the boundary vector. Taking the layer limit now gives (2) by the uniform product estimate at fixed lattice in Plane section 3, with finitely many component choices. The parity and Hermitian polarizations give the same statements on all finite matrices of half-words.

## 4. Passage to the physical sector

Restrict now to spatial and temporal entries in $K=\ker(F\to\operatorname{Aut}(T))$, using $L_K=C_K(\boldsymbol b)$. On these components the torus spin part of the **physical** integral is the same free AP system in every sector, independent of the links. For semisimple local words it may be divided out once. This is why no property of an auxiliary heat evolution for a torus zero mode is needed.

For a precise normalization let $B_{\mathbf1,0}$ be the trivial **empty torus boson integral**, restoring any face constants removed in [Torus backgrounds](component_torus.md). Let $Z_{\rm spin,T}$ be the trivial positive torus Pfaffian. Use as divisor
$$
          R_N=|\Gamma|^{3V-3}\,B_{\mathbf1,0}\,Z_{\rm spin,T}\,
                                             J_{\mathbf1,1,N}(1),           \tag{6}
$$
where the last factor is the simply connected untwisted semisimple vacuum of [Blocking](component_blocks.md), with trivial central correction. In (6) and below use unit empty factors in zero dimension. Divide the physical $I_a$ of Component sum by $R_N$. To compare in (1) use the **same** factor without $Z_{\rm spin,T}$, and replace $J_{\mathbf1,1,N}(1)$ by $e^{\widetilde U_N^A-U_N^A}J_{\mathbf1,1,N}(1)$ in the divisor. These are positive numbers independent of the components. Positivity on the comparison side applies to the pulled-back physical insertions with common normalization.

Indeed expand the two integrals by Component sum (7). In each term the torus boson contributes its common integral ratio and the central multiplicity ratio is bounded independently of $N$. The remaining difference obeys Blocking (1) divided by the untwisted compensated empty coefficient with positive limit. Use sections 3–4 of Torus backgrounds for the suppressed terms. All comparison pullbacks can be taken on opposite disjoint open halves for sufficiently high retained level $t$ by Blocking section 6. At fixed spatial components they are the same half-words for every temporal choice. The extra labels in a local parallel frame are unchanged by our fixing of crossing links, which used $H$ only. The scalar correction is a correction on sublists with no shared contacts across disjoint halves. Consequently for fixed compact supports and margin, pass first to a common subsequential limit in $N$ at fixed period, then let $t$ increase. All entries satisfy (2) in the positive-kernel formulation and hence (3) for the **physical limits**. No uniform layer bound over increasing lattices and no positivity of a separately normalized twisted Pfaffian with insertions was used.

At fixed period one can take these limits by the finite seminorm bounds in Blocking, first on countable dense tests. For $a$ outside $K^4$ the normalized physical words vanish by Torus backgrounds together with the fixed-period bounds. This also holds for general lists of torus labels at polynomial cost there. For $a$ inside $K^4$ the surviving terms give the common untwisted Maxwell functional on torus labels, multiplying the just constructed forms on semisimple words. The statements extend to joint tests by the Fourier argument in Blocking. The signs of complementary orientations are unchanged in each step, and any of the four axes can be used as time.

[The finite tests](check_component_reflection.py) use a nonabelian centralizer, a nonsplit quaternion extension and twisted spatial cosets. They separately check the multiplication on boundary gauge invariants and the signs of the two spin blocks.
