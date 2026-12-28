# One admissible connection for several overlap representations

An exact R-symmetry calculation for SQCD needs more than a gap in each fermion block. It needs a relation between their **integers on the same field**, including configurations far from the identity links. Here we prove such a relation. [Winding](winding.md) removes the logarithm hypothesis in the theorem and gives a sharp cancellation test on the original gauge collar, including an exception at large rank. [Local descent](index_current.md) gives a statement about the densities themselves.

We extend the [cubical action argument](../cubical_index_action.md) (blob `6a75ba42ed36c7816789e5a38dad2c99fc919022`) and the [center index argument](../nonabelian_center_index.md) (blob `2d17682fdcb527df320e3797973cdd1b4a13802c`). Their $SU(2)$ result and constants remain unchanged. Our estimates work simultaneously in arbitrary unitary blocks, in both operator and Hilbert–Schmidt norms. Each interpolation in this note is an auxiliary construction on a fixed configuration. There is no subdivision of the physical measure.

## 1. Statement and a choice of collar

Let $D_0$ be a compact Lie group represented faithfully by a direct sum $R_*=\bigoplus R$ of finitely many unitary matrices, including the color blocks whose indices are sought. A real color block means its complexification. We also allow complex colors for index tests without defining a chiral gauge measure. Use the Wilson kernel, chirality, antiperiodic cuts and half-normalization of [Regulator (2)](regulator.md#1-a-simultaneous-admissible-measure). Define $\nu_R=-\operatorname{Tr}\operatorname{sign}(H_R)/2$. On each plaquette $P$ require
$$
      \|1-R_*(P)\|_{\rm op}\le 1/60,\qquad
         \log R_*(P)\ \in\ dR_*(\mathfrak d_0) ,                             \tag{1}
$$
with the principal matrix logarithm. The second condition is a **simultaneous** logarithm, not one abstract logarithm per factor. With the mandatory blocks of Regulator including $L$ the first bound holds, since the faithful Hilbert–Schmidt chord is at most $\sqrt2/120$. The second holds on a sufficiently small neighborhood of the identity.

**Theorem.** Under (1) there is a smooth principal $D_0$ bundle with connection on the original cubical torus with these exact edge transports in the chosen frames. Its representations have component curvatures of operator norm less than $1/40$. On a unit four-cell $K$ based at $x$, with the coordinate orientation $1234$, put
$$
 \begin{aligned}
      q_R(K)&=\frac1{8\pi^2}\int_K\operatorname{tr}_R(F\wedge F),&
      A_R(K)&=\frac14\sum_{\text{24 faces of } K}
                                       \|1-R(P)\|_{\rm HS}^2.
 \end{aligned}
$$
These are smooth gauge-invariant functions of the edges of that cell. Then
$$
      \nu_R=\sum_K q_R(K),\qquad
           8\pi^2 |q_R(K)|\ \le\ C_R A_R(K),                               \tag{2}
$$
where $C_R=5/4$, improvable to $7/6$ for a block with operator chord at most $\sqrt2/120$. In particular the primary Wilson deficit $\sum_p 2\operatorname{Re}\operatorname{tr}_L(1-P)$ is at least $8\pi^2(6/7)|\nu_L|$. With the indicated trace convention $q_R$ integrates **minus** the degree-four Chern character. In a fixed lift of an oriented face, the integral of the abelian projection of $F$ is the same projection of $\log R_*(P)$, with $P$ the positive ordered boundary product.

For bare actions requiring (1) with $D_0=G$ there is always the following optional version of [Regulator (1)](regulator.md#1-a-simultaneous-admissible-measure). Choose $r>0$ sufficiently small that $\|1-L(h)\|_{\rm HS}\le 2r$ implies the simultaneous logarithm condition, and insert $b(\|1-L(h)\|_{\rm HS}^2/r^2)$ in $f$ before convolution. Existence follows from the local diffeomorphism of the exponential at zero, continuity of each $dR$, compactness and faithfulness of $L$. Then (1) holds on the closed support by the triangle inequality. This choice preserves the positive-type construction, all kernel bounds, strict positivity near the identity, and the fixed-volume and weak-limit arguments that use those properties. It is a change of the collar when the extra factor is used. For the original one see [Winding](winding.md).

## 2. Cubical extension in the group

Identify $D_0$ with its image. Use a fixed order of the four directions. After some directions have been extended, at each slice of the remaining discrete lattice there is a bundle and connection in those continuous directions. Remaining links are smooth isomorphisms between endpoint bundles. Initially these are just the original fiber frames and link matrices. Extend the next direction $t$ using a product slab. Pull the upper data into the lower slice by the longitudinal isomorphisms, use zero longitudinal potential and identify the upper end by those isomorphisms. For slab coordinate $u\in[0,1]$ let $s=\xi(u)$ with $\xi$ smooth, constant zero and one near the respective ends, $\xi(1-u)=1-\xi(u)$ and $0\le\xi'\le1.001$. Integrate a symmetric smooth interior cutoff of height at most one and integral greater than $1/1.001$, then normalize, to get such a function. Interpolate by
$$
              A_i(s)=A_i^0+sB_i,\quad B_i=A_i^1-A_i^0,\qquad
              U(s)=e^{sX}U_0,\quad X=\log(U_1 U_0^{-1}).                    \tag{3}
$$
Here $i$ is continuous, $U$ is a remaining transverse link, and subscripts $0,1$ are the two slices in the pulled-back frames. These formulas commute with changes of frames on the lower bundles. Near the seams the two descriptions coincide after gluing and have all derivatives matched. Old transverse data and every old edge transport are preserved. A closed cell uses only its own edge data. The construction also works for disconnected groups since the slab identification is by the given bundle map.

We explain why the logarithms stay in the Lie algebra. If a differentiable path $P(s)$ in the subgroup starts with a principal log in its Lie algebra and stays at chord at most $1/40$, the same is true all along it. The good set is closed. It is open along the path by the inverse function theorem for the exponential at $Y=\log P(s)$ in the subgroup. Indeed its translated differential is the restriction of $\int_0^1\operatorname{Ad}_{\exp(vY)}\,dv$, within $\|Y\|_{\rm op}<1$ of the identity as an operator in matrix norm. The inverse local branch agrees with the ambient principal logarithm. This argument applies to every remaining transverse discrete plaque as it moves from its old value. A longitudinal relative matrix for the next step is such a plaquette up to inversion and conjugation. It suffices therefore to prove the bounds below, which use just unitarity once (3) is defined.

## 3. A norm estimate uniform in the block dimension

For each pair of directions use the chord of the plaquette for two discrete axes, $(\nabla_i U)U^{-1}$ for one continuous axis $i$ and one discrete edge, and $F_{ij}$ for two continuous axes. In the first case use the matrix $1-P$ in taking norms. Write $D$ for the incoming maximum operator norm in a block and $f$ for the individual magnitudes, taken **either** in operator norm or throughout in Hilbert–Schmidt norm in that block. Assume $D\le1/40$. Put $h=1.0001$. By the spectral theorem $|X|\le h |1-e^X|$ in both norms for a principal log here, since $h^2(1-D^2/4)>1$. An outgoing pair containing $t$ is bounded by $1.002$ times its incoming magnitude, using $\xi'X$ or $\xi' B_i$.

For a transverse pair denote its endpoint magnitudes by $f_0,f_1$. Its four sides are the two longitudinal pairs on their respective two edges, repeating an endpoint at the same continuous coordinate if necessary. We claim the bound
$$
   (1-s)f_0+s f_1+D s(1-s)
                 \left[1.08(f_0+f_1)+3.04\sum_{\rm sides}f_e\right].           \tag{4}
$$

* For a transverse product of four discrete factors, each factor or inverse in (3) has speed bounded by $h f_e$. Its second derivative is bounded by $h^2 D f_e$. In a cross term charge one differentiated factor by its operator bound $hD$ and the other by $h f_e$. Thus the norm of the second derivative is at most $4h^2D\sum f_e$. The Dirichlet Green kernel on $[0,1]$ has integral $s(1-s)/2$. Applying it to the error from affine interpolation gives (4).
* For two continuous directions the error from affine interpolation is $-s(1-s)[B_i,B_j]$, bounded by $2D s(1-s)|B_j|$.
* For a mixed face set $C(s)=(\nabla_i U(s))U(s)^{-1}$. Transport the right connection difference to the left by $U_0$, denoting the result by $B_r$, and the left difference by $B_l$. Write $Y=\nabla_i^{A_l^0} X$ in the adjoint bundle and $J_s=\int_0^s\operatorname{Ad}_{e^{vX}}dv$. Differentiating (3) gives
$$
 C(s)=J_s Y+\operatorname{Ad}_{e^{sX}}C(0)+s B_l-s\operatorname{Ad}_{e^{sX}}B_r .
$$
Since $|[X,Z]|\le2\|X\|_{\rm op}|Z|$ and conjugation is isometric, $\|J_1-I\|\le\|X\|_{\rm op}$. Thus $|Y|\le1.027(f_0+f_1+|B_l|+|B_r|)$. The mean rotations on $[0,s]$ and $[s,1]$ differ by at most $\|X\|_{\rm op}$, by integrating $2\|X\|_{\rm op}|u-v|$ across the intervals. This gives $\|J_s-sJ_1\|\le s(1-s)\|X\|_{\rm op}$. The $C(0)$ term has second derivative at most $4\|X\|_{\rm op}^2 f_0$, and the last term differs from its chord by at most $2s(1-s)\|X\|_{\rm op}|B_r|$. These inequalities give (4) since $1.027 h+2h^2/40<1.08$ and $(1.027+2)h<3.04$.

For the maximum operator norm it follows that $D'\le\max(1.002D,D+3.58D^2)$. Four iterations from $1/60$ are less than $.02148<1/40$. This proves the induction used in section 2 simultaneously on all blocks, by applying (4) to all intermediate heights as well.

For the Hilbert–Schmidt calculation, in a cell integrate the squares of the magnitudes over the continuous axes and average over endpoint choices of discrete axes complementary to each pair. Sum over the six unordered pairs. The initial sum is $A_R(K)$, the final one $\int_K\sum_{i<j}\|F_{ij}\|_{\rm HS}^2$. At one step let $T,L_1$ be the square roots of the transverse and longitudinal sums. For the affine part of (4), Jensen and $\int_0^1\xi(u)\,du=1/2$ give norm at most $T$. The two endpoints added have norm at most $2T$. The sums over the four sides have norm at most $4L_1$. Indeed Cauchy costs four in the square, and each incoming longitudinal orientation contributes to two other transverse-axis choices, at two endpoints each, with the discrete endpoint average or repeated continuous value. This gives a further factor four in the square. Finally $|\xi(u)-u|\le.001$, so $\|\xi(1-\xi)\|_2\le1/\sqrt{30}+.001<.184$. Consequently
$$
   T'\le a T+b L_1,\qquad L_1'\le c L_1,\qquad
   a=1+2(.184)(1.08)D,\quad b=4(.184)(3.04)D,\quad c=1.002 .
$$
The squared norm multiplier is at most $\max(a^2+ab,b^2+c^2+ab)$ by the Gram row sums. The four successive products, using the recurrence for $D$ starting at $1/60$ or $.01179>\sqrt2/120$, are respectively less than $1.243$ or $1.163$. [The rational replay](check_index.py) verifies these inequalities. Now $|\operatorname{tr} F\wedge F|\le\sum_{i<j}\|F_{ij}\|_{\rm HS}^2$ per unit volume by the isometry of the Hodge star. Each face belongs to four cells, and $\|1-R(P)\|_{\rm HS}^2=2\operatorname{Re}\operatorname{tr}_R(1-P)$. This proves the asserted bounds.

## 4. Gap-preserving moves and the signed density limit

For any coordinate rectangle with sides $a_i,a_j\le1$ in a represented connection of section 2, sweep it by subrectangles from a base corner. Differentiating the boundary transport gives the integral of the curvature conjugated by open transports, with the fixed-endpoint terms canceling. Equivalently choose a frame parallel on all segments in one direction and on the starting perpendicular segment, then integrate the derivative of the remaining connection component. Thus the path of holonomies from identity has length at most $a_i a_j/40$ in operator norm and lies in the principal chart. Projecting the logarithmic derivative onto the abelian summand of the Lie algebra leaves exactly the curvature integral, because conjugations by connected transports in a disk frame and the adjoint factors in the exponential derivative act trivially there. With the shift convention $U_{xy}$ transports from $y$ to $x$, its infinitesimal expansion in a smooth frame is $I+a A_\mu+O(a^2)$, so the based product with positive steps $i,j,-i,-j$ gives the positive curvature sign. This proves the assertion on face integrals in section 1.

Use the copied-shift argument of [the center proof, section 2](../nonabelian_center_index.md#2-the-mass-one-index-is-unchanged-by-each-split) based on [Yuan, section 4.3](https://arxiv.org/html/2612.01398v1#S4.SS3). Trisect one coordinate edge length in the mesh, using the **exact** parallel transports of the single connection. Identify frames along that axis and place a spin cut on the final wrapping child when needed. The longitudinal shift is a three-cycle of slots times a block diagonal tuple with the old shift in one slot, identity in the other two. Use a slot order giving the old shift in slot one. Initially copy the old transverse shifts in all three slots. Each true transverse shift is within $2/(3\cdot40)$ of its copy by the rectangle estimate. Including the three adjoints the Wilson kernel change is at most $4/40$. In the copy tuple the switch cost is $\le1/40$ also when the three-cycle is replaced by any real orthogonal slot rotation. Such rotations commute with all copied transverse shifts. Hence the gap is at least $\sqrt{1-30/40}=1/2$ by [Regulator (3)](regulator.md#1-a-simultaneous-admissible-measure). Straight Hermitian interpolation from the true operator to the copy keeps a gap $\ge2/5$.

Rotate the three-cycle in $SO(3)$ of slots to $\operatorname{diag}(1,-1,-1)$. The first slot is then the old kernel, the other two deform by $\Gamma(1+s W_\perp)$, $1\ge s\ge0$, where $W_\perp$ is the sum of the other Wilson increments. This is Hermitian and gapped by one since $\operatorname{Re}W_\perp\ge0$. Both final spectators have zero sign trace even at individual sites. All paths have uniformly bounded operator norm, length in operator norm and hopping range in child units. Thus the sign trace is unchanged. Complete rounds give meshes of step $a=3^{-j}$ with the original integer.

Here is a direct density calculation on these meshes, to specify both sign and locality for the next theorem. It is the resolvent expansion of Adams [hep-lat/0009026v2, (37)–(43)](https://arxiv.org/pdf/hep-lat/0009026v2#page=11) in the present Clifford convention, using fixed-degree polynomial approximation for the leading diagonal term. It works on a fixed smooth bundle of arbitrary unitary rank and needs no uniform continuum threshold as the original period varies. Define
$$
    C_i=(T_i+T_i^\dagger)/2,\quad S_i=(T_i-T_i^\dagger)/2,\quad
    W=3-\sum_i C_i,\qquad B=W+\gamma_i S_i .
$$
Then $H=\Gamma B$ and
$$
 H^2=L_0+V,\quad
 L_0=W^2-\sum_i S_i^2,\qquad
 V=\sum_i\gamma_i[W,S_i]-\sum_{i<j}\gamma_i\gamma_j[S_i,S_j].
$$
The rectangle bound gives $\|V\|=O(a^2)$, so $L_0$ has a fixed positive lower bound at small step. In the site diagonal of $-\frac12\Gamma B(H^2)^{-1/2}$ use the integral $\pi^{-1}\int_\mathbb R(H^2+t^2)^{-1}dt$. The terms with zero or one $V$ have spin trace zero. With $G_t=(L_0+t^2)^{-1}$ the remaining leading product is
$$
          -\frac1{2\pi}\int_\mathbb R\Gamma B G_t V G_t V G_t\,dt .
$$
The integrated remainder is $O(a^6)$ in operator norm, by the exact resolvent identity with three $V$'s and four resolvents, each bounded by $C/(1+t^2)$. The site trace costs only the fixed block size.

After dividing by $a^4$ in the leading term one can take the frozen symbol of every factor at the point of the diagonal, with $V$ replaced by $V/a^2$. To see this, for fixed $t$ approximate $G_t$ uniformly on the enclosing positive spectral interval by a polynomial in $L_0$. Its error in the scaled product is bounded by a constant times the uniform approximation error, since $V/a^2$ is bounded. For a fixed polynomial only finitely many steps from that site occur. In a smooth local frame the shifts converge there to ordinary free shifts. In a commutator $[T_i^\sigma,T_j^\tau]$, $\sigma,\tau=\pm1$, factor the rectangle and the common path. After division by $a^2$ its coefficient tends to $\sigma\tau F_{ij}$ multiplying the shift by $\sigma e_i+\tau e_j$. Convergence is uniform over the torus by finitely many trivializing patches, with the spin line trivialized locally too. At sufficiently small $a$ the finite paths have no winding. The diagonal of the resulting polynomial on the infinite lattice is its Fourier average. Remove the polynomial approximation and then integrate in $t$, using $C(1+t^2)^{-3}$ domination. This proves uniform convergence for the fixed connection without interchanging an unbounded path expansion with the trace.

In dimensionless momenta $p$, put $s_i=\sin p_i$, $c_i=\cos p_i$, $w=3-\sum_i c_i$, $\omega^2=w^2+\sum_i s_i^2$. The symbols of $B,L_0,V/a^2$ are respectively $w+i\gamma_i s_i,\omega^2$ and
$$
    V_F=\sum_{i<j}
       \left[i(\gamma_i s_j c_i-\gamma_j s_i c_j)
                             -\gamma_i\gamma_j c_i c_j\right] F_{ij}.
$$
Using $\Gamma=\gamma_1\gamma_2\gamma_3\gamma_4$ as in the [donor grading rule](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean#L46-L49), the part of $\operatorname{tr}\Gamma B V_F^2$ even in all four momenta is
$$
 \begin{aligned}
       8J(p)\,\mathcal P(F),\qquad
       J&=w\prod_i c_i-\sum_i s_i^2\prod_{j\ne i}c_j,\\
       \mathcal P(F)&=\operatorname{tr}_R(F_{12}F_{34}
                          -F_{13}F_{24}+F_{14}F_{23}).
 \end{aligned}
$$
In detail, four distinct gamma matrices are required. Either the scalar $w$ multiplies two two-gamma terms, or the $i\gamma_i s_i$ term multiplies one one-gamma and one two-gamma term. Evenness forces the other sine to be $s_i$ too. For $F_{12}F_{34}$ and $i=1$ the latter coefficient before the trace and the reversed ordering is $-s_1^2 c_2 c_3 c_4$. Permutation of the four axes with its orientation sign gives the rest. The two orderings agree under the color trace.

Now $\pi^{-1}\int_{\mathbb R}(\omega^2+t^2)^{-3}dt=3/(8\omega^5)$. Also $J/\omega^5$ is the signed round volume density for the map $p\mapsto(w,s_1,\ldots,s_4)/\omega$ to $S^4$, by the determinant of the unnormalized vector and its four derivatives. The negative first pole has a single preimage at zero with orientation $-1$, since every other simultaneous sine zero has $w>0$. Hence the integral with normalized torus momentum measure is $-(8\pi^2/3)/(2\pi)^4=-1/(6\pi^2)$. The signs and factors give
$$
     a^{-4}\nu_{R,a}(x)
       :=-\frac1{2a^4}\operatorname{tr}\operatorname{sign}(H_R)_{xx}
          \ \longrightarrow\ \frac{\mathcal P(F(x))}{4\pi^2}
          =\frac1{8\pi^2}\frac{\operatorname{tr}_R(F\wedge F)}{d^4x}.          \tag{5}
$$
Consequently the sum over the child sites in each half-open unit cell tends to its $q_R(K)$. The **total** sum is the unchanged original sign trace with factor $-1/2$. This completes the proof of (2), including rectangular tori and all cuts. It also fixes the orientation left optional for absolute indices in the [smooth comparison](../smooth_index_bridge.md).

## 5. An immediate consequence

If real coefficients $a_R$ satisfy $\sum_R a_R\operatorname{tr}_R XY=0$ on $\mathfrak d_0$ for every $X,Y$, then $\sum_R a_R q_R(K)=0$ on each cell, hence $\sum_R a_R\nu_R=0$. This includes direct sums, independent simple factors, the full matrix of abelian pairings and mixed invariant traces without any assumption about integral instanton normalization. In the original collar the relevant algebra $\mathfrak d_0$ can be determined *from the supported plaquettes*. This is done in [Winding](winding.md). Equality of the **overlap site densities** is a separate issue. The [local current theorem](index_current.md) gives their difference as a lattice divergence.
