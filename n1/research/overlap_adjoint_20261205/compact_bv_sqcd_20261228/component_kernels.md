# Minimal kernels in a component background

The continuous generators in a disconnected group may be reducible on an irreducible representation of the full group. Even two **equivalent** copies of a connected representation can be coupled by the components. A leading singular-kernel argument then sees a trace over the multiplicity, which by itself can vanish. We show how to recover minimality and the [Yukawa interpolation theorem](kernel_products.md) on the base torus. The calculation also identifies the flat, untunable zero modes.

## 1. The local frame and the component image

Take a smooth principal $G$ bundle on the flat unit four-torus, $G$ compact. Put $H=G^0$ and $F=G/H$. Choose a component frame at a base point. The image $D$ of the four component holonomies in $F$ is abelian. Write $K$ for the inverse image of $D$ in $G$. There is a reduction to $K$ obtained by parallel transport of the chosen component coset, since $G/K$ is discrete and the coset is fixed by these holonomies. Use this reduction throughout. We do **not** assume the holonomies have commuting representatives in $K$. The spin structure has the four antiperiodic cuts. All variations can be supported inside one prescribed closed ball with nonempty interior in a trivializing chart.

Call an irreducible unitary complex $K$-module $R$ charged if $H$ acts nontrivially. In a local frame its restriction has the form
$$
           R|_H=\bigoplus_{\alpha} E_\alpha\otimes M_\alpha          \tag{1}
$$
with distinct irreducible $H$-types $E_\alpha$. The types make a single orbit under $K$, since the sum over any orbit is invariant. Thus for charged $R$ every type is nontrivial. For example the adjoint on a single orbit of simple ideals is already irreducible over $\mathbb C$ for $K$, since its distinct $H$-types occur once and are permuted transitively. The center of the Lie algebra is neutral in this terminology.

**Results.**

* Arbitrarily small smooth changes of the connection in the allowed ball give minimal chiral kernels for a finite list of charged irreducible $K$-modules simultaneously. This is an open dense condition, with the same component holonomies. Minimal means total complex kernel dimension equal to the absolute index.
* For a neutral module, each character of $D$ contributes one parallel two-spinor in **each** chirality per complex copy precisely when it takes the value $-1$ on all four holonomies, and otherwise contributes none. By one parallel two-spinor we mean the full complex two-dimensional constant spin space in the flat spin-color frame. The same statement holds for the half-overlap at every even mesh with this component cocycle.
* With minimal charged kernels, the multiplication by local scalar profiles between one charged irreducible matter color and the active simple adjoint orbits gives all complex rectangular test matrices, subject just to the symmetric-square rule on an equivalent adjoint copy. As in the connected case this is an open dense statement for a prescribed ball and finite list, and it persists on sufficiently fine link samples.

For the second assertion use simultaneous diagonalization and the shifted free momenta. Spin and character holonomy must cancel in every direction for momentum zero. On the lattice all sines must vanish and the Wilson real part must be negative, which permits only that same origin. There is no topological index contribution from these flat modes. In particular a component sector can have identically zero vacuum even in an index-zero real block.

## 2. Projection of local solutions

A local elementary fact will be useful twice. Let $R$ be any unitary $K$-module, let $E$ be an $H$-type and let $P:R\to E$ be an $H$-intertwiner. A global chiral harmonic spinor $u$ with $Pu=0$ in one open subball takes values there in the spin space tensored with
$$
                   \bigcap_{k\in K}\ker(P R(k)).                    \tag{2}
$$
This is the largest $K$-submodule in $\ker P$.

To prove it, pull the bundle back to the connected cover corresponding to the kernel of the component homomorphism. It has an $H$ reduction determined by the starting frame. The projection by $P$ on this reduction is a map of associated bundles commuting with the Dirac operators. By weak unique continuation the projected spinor vanishes throughout the cover. Over the original subball the frames reached from the starting frame include every component in $D$ by surjectivity onto that image. In each component all choices of connected frame give the same vanishing by $H$ equivariance. The possible spin sign on returning does not change the zero. This proves (2). In particular:

1. For irreducible $R$ and any nonzero $P$, projection of the global kernel into **local solutions on the ball** is injective.
2. For any one nonzero $u$ and a fixed type in (1), its component functions $u_{\alpha,p}$ in a multiplicity basis are linearly independent as local sections. Apply the first assertion to every nonzero multiplicity covector.
3. For inequivalent irreducible $K$-modules with a common $H$-type, the images in that type from one nonzero projection of each are in direct sum. Apply (2) to the sum of the projections on the direct sum of the modules. No nonzero $K$-submodule is in its kernel by inequivalence. This argument does not assert pointwise independence of solution values.

## 3. Removing the extra pairs

Suppose there is no minimal connection in some open neighborhood for a charged irreducible $R$. Take a smaller open set of constant positive kernel dimensions in both chiralities, as in [Minimal kernel section 2](minimal_kernel.md#2-a-pointwise-identity). For any positive harmonic $u$ and negative harmonic $v$ there, the local first variation and its iterates give
$$
                     v(x)^*(\gamma_\mu\otimes B)u(x)=0              \tag{3}
$$
for every $B$ in the associative algebra of the continuous generators, by [Minimal kernel (2)–(6)](minimal_kernel.md#3-closure-under-color-multiplication). The bracket and anticommutator steps do not require irreducibility. The Casimir is invertible because every type is nontrivial. By connectedness of $H$ and Schur orthogonality, that algebra is the direct sum of $\operatorname{End}E_\alpha\otimes1_{M_\alpha}$. As the four spin matrices fill the chiral Hom space, (3) implies only
$$
       F_\alpha(x,x)=0,\qquad
       F_\alpha(x_1,x_2)=\sum_p
                    u_{\alpha,p}(x_1)\otimes\overline{v_{\alpha,p}(x_2)} .
                                                                        \tag{4}
$$
This is the multiplicity trace mentioned above.

We show that all mixed jets of $F_\alpha$ vanish on the diagonal. We record the local inverse detail needed when the bundle is globally twisted. In the chosen ball the Dirac operator splits **exactly** by (1), with identical entries on multiplicity copies. A local parametrix may be chosen in the same blocks and tensored by identity on the multiplicities. On smaller concentric subcharts the actual reduced Green kernel differs from this local parametrix by a smooth kernel. Indeed a two-sided elliptic parametrix is unique modulo smoothing after interior localization. One can also apply the two Dirac operators in the two variables to the difference. In either variable the delta terms cancel, leaving smooth kernels there since the zero projection is smooth. Applying once more and adding the two squares gives an elliptic operator on the product, so the difference is smooth. This argument requires the parametrix to all orders in the neighborhood. Retaining just the principal pole in every off-block entry would not justify the next induction.

Use [Independent kernel products section 3](kernel_products.md#3-all-transverse-derivatives). Suppose all jets below order $m\ge1$ have vanished for all such $u,v$ and connections. The degree-$m$ Taylor term has the form $P_m(h_1-h_2)$. Vary $\partial_{1,n}^{m-1}F_\alpha(x,x)=0$ in a fixed real unit direction $n$, using the connection variation $i\gamma(n)T\phi$ with support off $x$ for every real Lie direction $T$. The singular terms factor through $F_\alpha$ because of the common local inverse just proved. The spin part of the leading coefficient is the identity in **both** slots since $\gamma(n)^2=1$. The leading coefficient of the reduced inverse times the variation is real, including in the conjugated slot. Thus with $T_\alpha=dE_\alpha(T)$, the radial derivative and the two Taylor coefficients give
$$
    \big[-\kappa\, T_\alpha\otimes1
                     +1\otimes\overline{T_\alpha}\big]P_m(n)=0,
                  \qquad \kappa=(m+1)/2>0                             \tag{5}
$$
on the color slots. In detail the differentiated pole contributes $(-1)^{m-1}(m+1)!/2$, the first tensor contributes $(-1)^m$, and the second tensor contributes $m!$. The result follows after multiplication by the squared radius and removal of the common constant. The smooth terms from kernel frames, off-block inverses and the nonlocal part of the parametrix disappear.

The commutator of two operators in (5) also kills $P_m(n)$. Subtract (5) for their Lie bracket. This leaves $(\kappa^2+\kappa)[T_\alpha,U_\alpha]$ on the first slot. A type with nontrivial semisimple action has no invariant vector for that derived algebra, by irreducibility for $H$ and normality of the derived group. For a nontrivial character take a generator with $T_\alpha=i b$, $b\ne0$. The coefficient of (5) is then $-(\kappa+1)i b$. In all cases $P_m(n)=0$. Varying $n$ finishes the induction.

For fixed nonzero $u,v$, the component functions in each family in (4) are linearly independent by section 2. They solve the local Dirac equations, with weak unique continuation for every linear combination. The full-jet span argument in [Independent kernel products section 4](kernel_products.md#4-from-the-jets-to-independent-test-matrices) gives a common point of full span. At this point the vanishing mixed jets of (4) would kill the identity pairing on the multiplicity space, a contradiction. This proves minimality on an open dense set. Finite intersection gives the simultaneous result.


## 4. Interpolation on an orbit of simple factors

Let $R$ be a charged irreducible complex matter representation of $K$, and let $R_o$ denote the complex adjoint on a simple orbit $o$. Use positive kernels for definiteness. Join $o$ to $R$ if some ideal in $o$ acts nontrivially on $R$. For one type $E_\alpha$ in (1), every adjacent orbit has some ideal acting nontrivially on this type, since the types are permuted transitively by $K$ and an orbit of ideals is invariant. Choose one nonzero multiplicity covector in this type and consider just the corresponding component of the local scalar output. This is legitimate on a ball since scalar tests there can be chosen in any local dual directions.

For the sum of the Yukawa products over adjacent orbits take a relation, extended by the constant-rank construction in [Independent kernel products section 2](kernel_products.md#2-the-action-on-the-fibers). For each active individual ideal $i$ in $o$, let $U_i$ be the projection of the global zero solutions on $R_o$ to this ideal. Let $V_\alpha$ be the projection of the global zero solutions on $R$ by the chosen covector. These spaces are isomorphic to the corresponding global solution spaces by section 2. The coefficients of the relation on $U_i\otimes V_\alpha$ for different $i$ in the same orbit are inherited from the **same** global matrix. Two cases occur.

* If $E_\alpha$ is inequivalent to the active adjoints as an $H$-module, the simultaneous action of section 4 of [Compact response](compact_response.md#4-realizing-the-two-ranks-and-separated-profiles) acts separately on each distinct local adjoint and on $E_\alpha$. This follows from the same Lie brackets on the local inverse singularities. Thus each tensor separately has zero diagonal.
* If $E_\alpha$ is the adjoint of ideal $i$, only that ideal acts on this type. The spin-color map is symmetric on the two equal **local** representations and detects the whole symmetric square under the diagonal special linear action. This yields vanishing on the diagonal of the symmetrized tensor. When $R$ and $R_o$ are inequivalent for $K$, the spaces $U_i,V_\alpha$ are in direct sum as local solution spaces by (2). Symmetrization on $U_i\otimes V_\alpha$ into $\operatorname{Sym}^2(U_i\oplus V_\alpha)$ is then injective. When $R$ and $R_o$ are equivalent, use their common global basis and restrict to symmetric global matrices from the start.

For clarity, when using a constant-rank neighborhood one can take the relation for the **full** summed output and project it as above. The relation continues to hold in the projected component throughout that neighborhood. In each of the resulting diagonal identities apply the transverse derivative argument [Independent kernel products (5)–(7)](kernel_products.md#3-all-transverse-derivatives), using the local inverse modulo smooth kernels from section 3 here. In the equal-type, inequivalent-global case write both sets of projected solutions in the common $H$-frame and use the same local parametrix also across the two global operators. This retains the symmetrization at every step. Hence the full mixed jets of each of the indicated tensors vanish. The local solution spaces have full jet span on an open dense set by weak unique continuation, also for the combined basis in the direct-sum case. It follows that the matrix for each adjacent orbit is zero. The finite-rank and openness argument proves the claimed simultaneous interpolation. When there is no active simple orbit this step is empty.

The transfer to sufficiently fine meshes uses [Minimal kernel (7)–(8)](minimal_kernel.md#4-sampling-a-common-minimal-connection) unchanged. All consistency calculations are in local smooth frames and the transitions are unitary. The common-index density limit on the given smooth bundle is also local. The flat neutral summands have the exact Fourier description of section 1. Scalar tests can use chosen components in one ball, smoothly extended by zero. Full-rank minors and strict profile compressions persist under sampling. In applying the result on real matter, complexify the scalar directions first and use the real form for the open minor conditions as in [Independent kernel products section 5](kernel_products.md#5-the-adjoint-and-real-profiles).

## 5. Examples of the distinction

* In $(S\times S)\rtimes C_2$ with an exchanging holonomy and simple $S$, the two adjoints give one orbit. Only the whole orbit has an invariant gluino projector for the component background.
* In $S\times C_2$ consider an adjoint matter multiplet tensored with the sign character, in a sector of surjective component image. Locally the tensor has the same symmetry as the adjoint bracket. The two **global** kernels transform differently around a sign loop. Their local projections have zero intersection, so the allowed Yukawa matrices between them are rectangular without a symmetry restriction.
* In $(SU(2)\times Q_8)/\langle(-1,-1)\rangle$ the component group is $C_2^2$. Take the product of the two defining quaternionic representations. The product descends, has real type and is irreducible for the full group. Its connected restriction is two copies of the defining doublet. For component image $C_2^2$, continuous variations only see the trace over those copies in (4). The commutator of the two quaternionic lifts is $-1$. One can realize the component holonomies in two directions by the commuting images of $(i,i)$ and $(j,j)$ in unit-quaternion notation, then add a connected instanton in a small ball. The argument does not replace the representation by two independently variable connected doublets.
* In $O(2)$ with the reflection component on all four holonomies the adjoint line is the sign character. The spin-color holonomy cancels in all directions. The constant positive and negative spin doublets are present for **every** connection in that component sector.

[Finite checks](check_component_kernels.py) illustrate the multiplicity, radial identity and twisted free spectrum. See [Twisted chiral probes](component_response.md) for the full scalar and spinor integral.
