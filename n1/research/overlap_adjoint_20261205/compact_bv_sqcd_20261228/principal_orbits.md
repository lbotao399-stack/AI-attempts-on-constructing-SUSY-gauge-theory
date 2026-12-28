# One principal stabilizer and a measure on the scalar quotient

For the unpinned mass limit of [Small mass (1)–(4)](higgs_limit.md), the link law can be separated from **all** scalar moduli, not only their length. We give the group-theoretic detail because a maximal Lie-algebra rank alone would give a false criterion for this separation. We use the whole compact group, including its components. The statement further identifies the stabilizer by a generic **real** scalar even when the integration runs over complex ones.

## 1. Principal points

Let $G$ be compact Lie, $W$ real orthogonal of dimension $n>0$, $E=W_{\mathbb C}$ and $\mathcal C=\mu^{-1}(0)$ for $\mu_X(z)=i z^\dagger Xz$. For the infinitesimal skew action put
$$
 T_z=\mathfrak g z,\quad
 N_z=(T_z+iT_z)^\perp,\quad
 k=\max_{w\in W}\dim_{\mathbb R} T_w,\quad m=n-k.
$$
On $\mathcal C$ the Gram of the real generators is real, so the complex rank is the real rank there. The maximum of the complex rank is $k$ by polynomial minors on the real form. Use
$$
           \mathcal C_*=\{z\in\mathcal C:\dim T_z=k,\
                             G_z\text{ fixes }N_z\text{ pointwise}\}.
$$
By [Small mass section 2](higgs_limit.md#2-the-moment-estimate-including-singular-strata) it is a smooth invariant set of real dimension $2n-k$, open relative to $\mathcal C$, and carries the entire limiting measure. In the local moment coordinates there a slice point near $z$ has stabilizer precisely $G_z$. Differentiating the moment gives tangent space $T_z\oplus N_z$ (real direct sum). The orbit map has derivative $L_z X=Xz$ on $\mathfrak m_z=\mathfrak g_z^\perp$. Write $D_z=\sqrt{\det(L_z^*L_z)}$.

**Theorem.** The compact groups $G_z$ for $z\in\mathcal C_*$ are conjugate in $G$. Their common type $H$ occurs at almost every $w\in W$ for real Lebesgue measure. In particular the real orthogonal $G_z$-modules $\mathfrak g_z,\mathfrak m_z$ are the same up to transport by conjugation. The type statement includes a possibly nonfaithful action on the scalars.

For the real assertion the full-rank locus is open and conull by a nonzero minor. At such a $w$, $G_w$ acts on the real normal space $N_w\cap W$ through a finite quotient by the maximal rank argument in Small mass. In the real normal tube the stabilizer off finitely many proper fixed subspaces is the kernel of that finite action. Projection of the new real normal to the old one is invertible and intertwines this kernel. Thus the full stabilizer fixes the new complex normal. Local tubes and a countable subcover give the conull assertion. It remains to compare two points in $\mathcal C_*$, possibly in distinct pieces of that locus.

## 2. A common complex orbit calculation

Here are details of the polar argument used in the proof. Choose a faithful orthogonal matrix realization of $G$, including the action on $W$ as a summand. A faithful unitary realization from [Regulator](regulator.md) may be realified and doubled. All complexified matrices now have real skew generators before taking complex linear combinations. In particular $\operatorname{Tr}X=0$ for $X\in\mathfrak g$. In the ambient general linear group
$$
                    G^{\rm c}=G\exp(i\mathfrak g)
$$
is a group with unique polar coordinates. To see this, the parametrization is the restriction of the unitary polar diffeomorphism, so is a closed embedded submanifold relative to the invertible matrices. Its translated tangent spaces are $\mathfrak g+i\mathfrak g$. Indeed logarithmic derivatives lie there by the adjoint exponential formula and have the full real dimension. Integral curves of left multiplication by the one-parameter groups of this algebra stay on the submanifold by local uniqueness and relative closedness. It is also stable by left $G$. This proves closure under products and inverses, including components. For any $q\in\mathcal C$ one has
$$
                      (G^{\rm c})_q=G_q\exp(i\mathfrak g_q).         \tag{1}
$$
In fact $\|\exp(itX)q\|^2$ has derivative zero at $0$ and second derivative $4\|iX\exp(itX)q\|^2$. Equality of the norms at $0,1$ forces $Xq=0$. This proves (1).

Every compact subgroup $K$ of (1) is conjugate into $G_q$ by an element of (1). We include the argument to control disconnected subgroups. Let $A=\int_K kk^\dagger\,dk$ with probability Haar. Minimize $\operatorname{Tr}(AP)$ on $P\in\exp(i\mathfrak g_q)$. This set is precisely the positive Hermitian part of (1) by polar uniqueness. It is stable under $P\mapsto k^\dagger P k$ since (1) is adjoint-stable. The functional is invariant under this operation. Its sublevels are compact by $A>0$, $\det P=1$ and relative closedness. Between distinct $P,Q$ in the set the path
$$
                P^{1/2}(P^{-1/2}QP^{-1/2})^t P^{1/2}
$$
also lies in the set. Tracing against $A$ gives a strictly convex function of $t$, by diagonalizing the middle factor. Hence the minimum is unique and $K$ preserves this $P$. Conjugation by $P^{1/2}$ works. Also, if $b\in G^{\rm c}$ conjugates a subgroup of $G$ into $G$, then $b^\dagger b$ commutes with that subgroup. The $G$ factor in the polar decomposition of $b$ gives the very same conjugation.

We next show that $G^{\rm c}E^{G_z}$ contains a dense open set in $E$ for each $z\in\mathcal C_*$. One can span $\mathfrak g$ with periodic generators $X_j$ with period $2\pi$. Indeed each element lies in the Lie algebra of the compact torus obtained by closing its one-parameter group, and each torus has a lattice basis. For $t\in\mathbb C^\times$ the matrices $t^{-iX_j}$ are single-valued Laurent polynomials by the integral weights and belong to $G^{\rm c}$ by polar coordinates. Consider
$$
        (t,y)\longmapsto \left(\prod_j t_j^{-iX_j}\right)y,
                      \qquad y\in E^{G_z}.                         \tag{2}
$$
The complex differential at $(1,z)$ contains $T_z+iT_z$ and $N_z$, hence is surjective. Its image contains a Euclidean open set, so is Zariski dense. By the constructible image theorem for morphisms over $\mathbb C$ ([Chevalley's theorem](https://stacks.math.columbia.edu/tag/054K)), the image contains a nonempty Zariski open subset of $E$. Here the source is just a product of algebraic tori and a linear subspace. No algebraicity of a chosen representation of an abstract complex group is required.

Take any second $z'\in\mathcal C_*$. A neighborhood of $z'$ is covered by $\exp(iX)q$ with $X\in\mathfrak m_{z'}$ small and $q\in\mathcal C_*$ near $z'$. This is the ordinary inverse function theorem on the direct sum $iT_{z'}\oplus T_{z'}\oplus N_{z'}$. In this neighborhood $G_q$ is conjugate in $G$ to $G_{z'}$ by the principal slice. Choose a point in the intersection with the dense open set from (2). Then $q=b y$ with $b\in G^{\rm c}$ and $y$ fixed by $G_z$. Thus $bG_z b^{-1}$ is a compact subgroup of (1). The two polar arguments show that a $G$-conjugate of $G_z$ is contained in $G_{z'}$. Interchange the two points to get the reverse inclusion up to conjugation. Dimensions and numbers of components agree. A closed subgroup with these two equalities is the whole group, proving the theorem.

## 3. The scalar and gauge laws

Give the quotient $\mathcal M_*=\mathcal C_*/G$ its horizontal Riemannian metric, with horizontal space $N_z$. Locally it is a smooth manifold, since the entire stabilizer fixes the slice. Its real dimension is $2m$. On the orbit the invariant metric volume is $D_z\,\operatorname{vol}G/\operatorname{vol}H$. Thus for an invariant test $a$,
$$
 \int_{\mathcal C_*}a(z)\frac{d\Sigma}{D_z}
          =\frac{\operatorname{vol}G}{\operatorname{vol}H}
                                   \int_{\mathcal M_*}a\,d{\rm vol}. \tag{3}
$$
This follows directly by a local horizontal and vertical determinant, or by the submersion coarea formula. For finite groups use counting volumes. The radial metric is conical by homogeneity, including at a free finite quotient. Null strata were dealt with **before** taking this quotient.

Let $a$ be a continuous gauge-invariant test of the scaled root $\sqrt t\,\phi_0$, with at most polynomial growth. Let $F$ be a continuous gauge-invariant test of the links. Tree transport gives the same leading root for each scaled site. In the notation of [Small mass (2)](higgs_limit.md), using the original regulator at fixed box and coupling,
$$
 \begin{split}
 \lim_{t\downarrow0}t^m Z_t[aF]
   &=K_\Lambda\,p_{\mathbf1}(1)^m
          \left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^{l-1}
             \mathcal I(a)\,\mathcal J(F),\\
 \mathcal I(a)&=\int_{\mathcal M_*}e^{-V\|z\|^2}a(z)\,d{\rm vol},\\
 \mathcal J(F)&=\int_{H^l} F(h)\,\mathcal W_g(h)
                p_{\mathfrak h}(h)\,\widetilde p_{\mathfrak m}(h)^2\,dh .
 \end{split}                                                       \tag{4}
$$
Use the same $H$ for every $z$. In the inner integral the simultaneous conjugation taking $G_z$ to $H$ preserves all traces, the cap, both real Pfaffian representations and the invariant link test. Equation (3) supplies the lost power of the volume ratio. Both normalizers are finite and strictly positive by Small mass. The same identity holds with absolute Pfaffian and the relative phase cost tends to zero.

After normalization this is independence of the point of the cone and the embedded gauge orbit of the links. Continuous joint tests of these two variables follow by approximation on compacts and the Gaussian tails. A mixed insertion which also specifies their **relative** color frame is a different function. For example one can transport a matter tensor along a loop and compare it with another matter tensor. For such tests retain the principal bundle of frames in the joint integral of Small mass before reducing to (4). Likewise a kernel with a bare vertex that varies with the background requires checking its chiral saturation. See [the projected vertex](principal_filter.md) for one such calculation.
