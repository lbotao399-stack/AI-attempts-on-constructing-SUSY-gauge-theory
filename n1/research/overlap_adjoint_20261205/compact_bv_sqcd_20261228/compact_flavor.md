# A compact flavor action on the entire doubled matter field

[Axial Ward (2)](axial_ward.md) is local and has the correct anomaly, but its auxiliary lift is generally nonperiodic. [Flavor BV](flavor_bv.md) therefore gives a quadratic antifield resolving the open algebra on the full field space. For a vectorlike block with a preserved complex structure there is also a **closed, compact action before passing to the summed fields**. The two descriptions are related by a local BV canonical transformation with its full source correction. A single irreducible real gluino has an obstruction to this strategy in a precise symmetry class.

## 1. A local involution

Let $W$ be a real orthogonal matter block of [Regulator](regulator.md), $D$ its gapped half-overlap, and suppose there is an orthogonal complex structure $I_W$ commuting with the gauge representation. Set
$$
       Z=i I_W,\quad Z^2=1,\quad Z^T=-Z,\quad
       J=\binom{1}{-1},\quad E=(D,\ 1),\quad L=\eta+X.
$$
Thus $Z$ is a Hermitian involution on the complexification and commutes with all spin and transport matrices. Use the notation $T$ of [Flavor BV (2)](flavor_bv.md). Define
$$
       \boxed{\displaystyle T_Z=T-J\Gamma Z E,\qquad
            T_Z\text{ in coordinates }(\eta,L)=
                  \begin{pmatrix}
                      \Gamma[Z-(1+Z)D]&\Gamma(1-Z)\\
                      0&\Gamma
                  \end{pmatrix}.}                                \tag{1}
$$
This uses only one occurrence of the sign operator, with neither a zero-mode projection nor a gauge-dependent choice of basis. The upper left entry is $-\Gamma$ on $Z=-1$ and $\Gamma(1-2D)$ on $Z=+1$. Both square to one by the circle relation. The upper-right entry has output in $Z=-1$, giving zero in the upper-right block of $T_Z^2$. Thus $T_Z^2=1$ also at $D=0,1$.

Let $\mathcal U$ be the group of unitary maps on $W_{\mathbb C}$ commuting with $G$ and $Z$, or any compact subgroup of it preserving the relevant scalar interactions with the assigned R character. It is closed under conjugation in the real basis for the full commutant since $\bar Z=-Z$. For the fermion block the action is
$$
         \mathcal L(U)=\tfrac12(1+T_Z) U+
                              \tfrac12(1-T_Z)\bar U .              \tag{2}
$$
It is a representation since both $U,\bar U$ commute with $T_Z$. On $L$ it induces exactly $P_+ U+P_-\bar U$. On the full fields it is uniformly bounded and exponentially local in the gapped regime, as is its inverse obtained with $U^{-1}$. The projectors need not be orthogonal. In defining-pair SQCD one uses multiplication by $i$ on the original defining columns regarded as real vectors. Then (2) works for the whole $U(f)_Q\times U(f)_{\widetilde Q}$ action on the fermions, for any number of colors. For the enhanced two-color group the restriction on $Z$ matters.

Write the positive generator as $v+a$ with $v$ real skew and $a$ imaginary symmetric for ordinary real Lie parameters. Both commute with $Z$. The infinitesimal action on $\Psi=(\eta,X)$ is $v+aT_Z$. It preserves the free doubled kinetic form. To see this, subtract the old action $v+aT$. The difference fixes $L$ and equals
$$
           -J a\Gamma Z E\Psi=-N\,\partial_\Psi^L\log\rho,
                 \qquad N=J a\Gamma Z C^{-1}J^T                   \tag{3}
$$
in the notation of [Flavor BV (3)](flavor_bv.md). Intrinsically use $J^T\partial_\Psi^L\rho=C E\Psi\,\rho$ without a logarithm. The matrix $N$ is symmetric because $Z,C^{-1}$ are skew, $\Gamma^T C=C\Gamma$, and the indicated coefficients commute. The contraction of two odd Euler entries against it vanishes. This proof uses only the free action for the difference, since all interactions are through $L$. The trace of the difference is zero, also at each diagonal site after tracing both spin and auxiliary blocks. Indeed it is a contraction of the symmetric $\Gamma Z C^{-1}$ with the diagonal skew block of $C(D-1)$, with the commuting symmetric $a$ included. Hence the infinitesimal flavor current divergence and trace are the same as in Axial Ward. For a site-dependent output multiplier the difference (3) is still an Euler rotation with a symmetric site matrix. It annihilates the action even before summation.

The determinant on the doubled columns is exactly $\chi_D(U)$ of [Paired mass (4)](paired_mass.md). This follows by the equal infinitesimal traces and the same zero-mode character there. For integration of this identity the **full** unitary commutant of $G,Z$ is connected, being a product of unitary multiplicity groups after resolving the two $Z$ eigenspaces. The kinetic and determinant identities hold throughout that commutant and restrict even to disconnected subgroups preserving a chosen interaction. The Berezin Jacobian is its reciprocal. A vector or chiral color with $Z$ reversed gives another valid lift.

## 2. The canonical transformation including flavor ghosts

Use the weighted BV conventions of [Gauge and SUSY (1)–(3)](bv.md). The flavor variables $v,a$ now have the odd coefficients of [Flavor BV (1)](flavor_bv.md); retain the ordinary ghost laws $s v=v^2+a^2,\ s a=va+av$. The square of the new linear field table vanishes identically since $T_Z^2=1$ and the link dependence is gauge equivariant. The same scalar and ghost rows as before apply. Use (1) on any subset of eligible doubled blocks. For those blocks the flavor quadratic antifield is zero. Keep it on the others. This gives (5) of Flavor BV with precisely the same right side.

In fact let $\theta$ denote the even doubled-spin antifields, and for the blocks being changed define the odd functional of ghost number $-1$
$$
       F=-\tfrac12\sum\theta^T N\theta,\qquad
           \mathscr T=\exp (F,-) .                                 \tag{4}
$$
Here $N$ is (3) including the odd coefficient $a$. It is independent of all fields. Since $\Delta F=0$, $\mathscr T$ preserves the BV Laplacian and bracket by the product rule. It fixes all spin antifields, adds $N\theta$ to each transformed $\Psi$ and shifts each affected flavor-ghost antifield by the corresponding derivative of $F$ as specified by the bracket. In particular the shift of the ghost antifields is required. It fixes the summed spinors since $(1,1)N=0$. With $H_g,H_F$ the original gauge and flavor lifts, including any $z^*$ action of [Rigid extension (2)](rigid_extension.md), one has the identity of densities
$$
        \mathscr T(\rho e^{H_g+H_F})
                        =\rho e^{H_g+H_{F,Z}} ,                    \tag{5}
$$
where $H_{F,Z}$ is exactly the just described closed lift on eligible blocks with unchanged terms on the others.

For a direct verification, the first-order term from the spin shear of $\rho$ is $(N\theta)^T\partial_\Psi^L\rho$, exactly the change of the linear source $-\theta^Ts\Psi$ times $\rho$ by (3). Gauge terms commute with (4) by invariance. Only a quadratic term in $\theta$ can remain in the exponent on each changed block, since the only changing kinetic factor is Gaussian and the flavor lift is linear in $\Psi$ with an additional ghost antifield term. Its two legs factor through $J^T\theta$. This is so for the old quadratic term, for both legs of the kinetic shift and for the shift of a ghost antifield. In the shift of the linear flavor lift it follows because the old spin action preserves $\ker(1,1)=\operatorname{im}J$. The exponential comparison is legitimate even at a zero of the gauge weight by factoring that unchanged weight first.

Apply $\Delta$ to the transformed density. The scalar anomaly is unchanged by (4). By the already proved closure and the antifield-linear identity of Flavor BV, any remaining quadratic matrix $J B J^T$ must satisfy $J B C E\Psi\,\rho=0$. In the free spin algebra the independent coefficients of $X$ force $B=0$ on the positive gauge support. The same argument can use the free spin exponential alone at any fixed supported links, since the transformation leaves the interactions unchanged. This proves (5) without a fermionic rank hypothesis. In a theory with independent flavor blocks the ghost-antifield shifts add, and no off-diagonal quadratic term is introduced.

**SUSY contacts.** With the global commuting ghost $z$, translations and the same initial supersymmetry source $H_S$ of [Rigid extension section 2](rigid_extension.md#2-exact-mixed-term-on-the-actual-finite-integral), the covariantly transported density is
$$
         \rho\,\exp(H_g+H_{F,Z}+\mathscr T H_S).
$$
In $H_S$ one just substitutes $\Psi+N\theta$ in every principal spinor reading, including those attached to a link or scalar antifield. In particular the supersymmetry-only density at zero flavor ghosts is unchanged. The full defect is obtained by applying $\mathscr T$ to $\Delta(\rho e^{H_g+H_F+H_S})$, **including the density**. This rule gives all mixed source coefficients, with no inverse of a fermion matrix. If the original untransported $H_S$ is kept instead, (3)–(4) of Rigid extension apply with the new $s_F$, deleting $M_F$ only on the changed blocks. The difference of these prescriptions is measured by $\mathscr T H_S-H_S$ and starts at mixed antifield degree. Periodicity of flavor does not remove the SUSY defect or turn the compact link integral into an integral over ghosts.

## 3. What fails for one real adjoint

The hypothesis on $I_W$ in (1) has content. Here is a limited obstruction, independent of the ansatz (1). Take the **free** half-overlap on a single nontrivial absolutely irreducible real color, for instance the adjoint of a connected compact simple group. Ask for a linear, translation-invariant differentiable axial circle acting on $(\eta,X)$, with all of the following properties:

* the action preserves the free doubled Gaussian and commutes with global color and proper hypercubic spin rotations,
* the summed column has the fixed transformation $L\mapsto e^{i\alpha\Gamma}L$,
* the infinitesimal symbol is continuous on the Brillouin torus.

There is no such action. The result also excludes a sequence just on growing even AP boxes if the infinitesimal convolution kernels have a uniform exponential bound in lattice units. It does not exclude nonlocal choices, changes of measured spin field, BV lifts or actions only on the physical summed algebra.

For the proof remove $i$ from the infinitesimal generator and write it in $(\eta,L)$ coordinates as $\begin{pmatrix}A(p)&B(p)\\0&\Gamma\end{pmatrix}$. The restriction to $L=0$ has $\exp(2\pi i A(p))=1$, so $A(p)$ is diagonalizable with integer spectrum. Multiplicities are locally constant, for example by small spectral contours, hence constant on the torus. In these coordinates the form before $C$ is
$$
                  \begin{pmatrix}D-1&1\\1&-1\end{pmatrix}.
$$
At the two self-inverse momenta $p=0$ and $p_\pi=(\pi,\pi,\pi,\pi)$, write $A^\sharp=C^{-1}A^T C$. Preservation gives
$$
       A^\sharp(D-1)+(D-1)A=0,\qquad
                   A^\sharp+(D-1)B+\Gamma=0 .                     \tag{6}
$$
At zero, $D=0$, so $A^\sharp=-A$. At this momentum proper rotations contain the lifts of every double-axis sign flip, acting up to a scalar by $\gamma_\mu\gamma_\nu$. They generate the even complex Clifford algebra, so by color irreducibility $A(0)$ is a linear combination of $1,\Gamma$. Both are fixed by $\sharp$, hence $A(0)=0$. At $p_\pi$, $D=1$ forces $A(p_\pi)=-\Gamma$. The spectra disagree.

On growing AP boxes neither momentum need occur. Use nearest representatives for the convolution coefficients on each box with the appropriate cut signs, and extend their Fourier sums to the whole torus. A uniform exponential bound gives uniform boundedness and equicontinuity. On a subsequence their uniform limit obeys the identities since the momentum grids become dense. In particular Gaussian preservation pairs $p,-p$ on each grid, rotations intertwine the exact grid symbols, and the period condition passes by continuity. This would give the same contradiction. The argument requires locality uniformly in the boxes, not a bound with an arbitrary prefactor depending on the volume.

There is also a stable version if reflections act on the axial generator by sign reversal, as for $\Gamma$. Adjoin any finite number of identical-color spinorial Gaussian spectators in ordinary spin frames with constant nondegenerate form $C$ times a symmetric multiplicity form. Permit arbitrary mixing with them, keeping $L$ unchanged as a measured column. On $\ker L$ at $p=0$ the kinetic form is nondegenerate. The rotation argument implies that the generator acts by a multiplicity matrix on each Weyl component, skew for a symmetric form there. Thus on each chirality the multiplicities of any integer $n$ and $-n$ agree. A reflection exchanges the Weyl components and reverses the charge, so their multiplicities also agree with each other. The total multiplicity of charge $+1$ is a multiple of four, counting the two spin entries and **suppressing the common color factor**. At $p_\pi$ the radical on $\ker L$ is exactly the original $\eta$ space. It is preserved and has generator $-\Gamma$ by pairing with $L$ in the full form. The nondegenerate quotient has the preceding multiple-of-four property, whereas the radical adds two units of multiplicity. This again contradicts constancy. Fixing the number and species of spectators gives the same AP limit argument.

## 4. The enlarged group in two colors

On the same free, color-covariant and properly rotation-covariant class of linear lifts with no extra spectators, even the compact $SU(2f)$ action on the chiral flavor copies of two colors has no such lift for $f\ge2$. Here require continuity of each infinitesimal symbol as above. In the complexified real matter space the color is the irreducible defining doublet with its alternating invariant form, and the multiplicity space has dimension $2f$ with a nondegenerate alternating form, since their product is symmetric. The group on the positive summed columns acts by the defining flavor representation and on the negative ones by its dual, up to the fixed identifications.

On $\ker L$ the representation type of the compact flavor group is constant in $p$. Indeed characters are continuous in $p$ by exponentiation and connectedness, and Haar character multiplicities are integer and continuous. At $p_\pi$ the nondegenerate cross pairing with $L$ requires the contragredient of the summed representation. Thus after suppressing color the only types are the defining and the dual representations, both of dimension $2f$. At $p=0$ each Weyl multiplicity space has dimension $2f$ and must be separately invariant by rotation covariance. Its representation must preserve the nondegenerate alternating multiplicity form by (6) with the prescribed summed generator in place of $\Gamma$. Neither of the two possible irreducibles preserves such a form when $2f>2$, already by the action of the center. This proves the obstruction. The argument does not address $f=1$ for the enhanced special unitary group. The central $U(1)$ of the vectorlike subgroup and its two independent $U(f)$ factors are covered by (1)–(5). For the full algebra the quadratic [Flavor BV](flavor_bv.md) formula continues to work without a choice of $Z$.

[Checks](check_compact_flavor.py) test (1)–(3) and (6), the character and the Lie algebra in a background with exact kernel and complementary kernel. The compactness obstruction concerns the stated class of transformations of fundamental fields. It is not a restriction on the periodic physical Ward action.
