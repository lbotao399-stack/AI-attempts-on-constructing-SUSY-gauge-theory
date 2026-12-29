# The unpinned small-mass limit of full hypermultiplet SQCD

We determine the leading measure of the [compact overlap model](hyper_lattice.md) with eight supersymmetry ghosts, a fixed nonzero gauge coupling and **no** choice of a Coulomb or Higgs vacuum. The soft mass runs to zero at fixed lattice. There is a signed limit, and the leading absolute vacuum has the same value. The largest-dimensional regular pieces of the vacuum quotient contribute with their ordinary metric volume and explicit compact gauge laws. Even a branch that exists classically can be subleading in this limit.

## 1. Formula

Take the representation, couplings, superpotential, scalar units and supported measure of [Hyper classical](hyper_classical.md) and [Hyper bound](hyper_bound.md). Use the original doubled action with $L=\eta+\chi$ for every spinor. Take $t>0$ common to all chiral scalars, $s=t^{-1/2}$, even periods on the four-dimensional box, $V$ sites and AP cuts on every spinor. Write $\tau_\Lambda$ for the tree cofactor of the ordinary periodic graph Laplacian as in [Small mass (2)](higgs_limit.md). For each link use probability Haar, for the real chiral scalar space $\mathcal V$ of dimension $2n$ use $(2\pi)^{-n}dv$ per site.

Let $\mathcal M$ consist of the regular parts of $F^{-1}(0)/G$ of largest real dimension $m$, as in [Hyper slices](hyper_slices.md), computed by [Counting (2)](hyper_branches.md). Use their ordinary quotient metric and volume $d{\rm vol}(q)$. Thus a tangent is measured on the horizontal representative $N_q$ of Hyper bound. Work locally with a representative of $q$ in formulas involving vectors. Set
$$
 \begin{aligned}
 H&=G_q,\qquad \mathfrak h=\operatorname{Lie}H,\qquad
             h=\dim H,\quad k=d-h,\qquad d=\dim G,\\
 l&=\operatorname{rank}_{\mathbb R}D_q=2n-k-m,\qquad
       a=h+m/2,\qquad b=d+n-a=(3k+l)/2 .
 \end{aligned}
$$
The symbol $a$ here counts **light spinors**, while $b$ counts massive colors in the symmetric vertex. The stabilizer acts trivially on $\mathfrak h$ and on $\mathcal N_q$ with real tangent $N_q$ by regularity and Counting section 1. Define the real $H$-module $B$ by
$$
      \mathfrak g\oplus\mathfrak g\oplus W
                    \ \simeq\ \mathbf1^{\,a}\oplus B                \tag{1}
$$
on restriction to $H$. Such a splitting exists because the trivial multiplicity on complexification is at least $a$ by [Hyper bound (3)–(4)](hyper_bound.md), and the real fixed space complexifies to the complex fixed space. This defines the isometry class of $B$, which may have trivial summands. No identification of the complex tangent with a conjugation-stable subspace of the original matter is needed.

Let $\mathcal W_g(U)$ be the actual plaquette density restricted to $H$ and put
$$
 \begin{aligned}
    p_0&=\operatorname{Pf}(CD_{\mathbf1}),&
    \widetilde p_B(U)&=\operatorname{Pf}\big(C(1-D_B(U))\big),\\
    \mathcal J_H&=\int_{H^{4V}}\mathcal W_g(U)
                            \widetilde p_B(U)\,dU,&
    K_H&=(2\pi)^{(3kV-m)/2}
      \frac{g^{3kV}}{2^{(3k+l)V}}
      \left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^{3V}
                \tau_\Lambda^{-m/2} p_0^{\,a}.
 \end{aligned}                                                     \tag{2}
$$
The integrals over $H$ use probability Haar with the **inherited** weight. Metric volumes in (2) include all components. The answer is
$$
 \boxed{\displaystyle
   \lim_{t\downarrow0} t^{m/2} Z(t)=
   \lim_{t\downarrow0} t^{m/2} Z_{\rm abs}(t)=
         \int_{\mathcal M}e^{-V|q|^2/2}K_H\,\mathcal J_H\,d{\rm vol}(q)
                 \ \in(0,\infty).}                                 \tag{3}
$$
Here $Z_{\rm abs}$ takes the absolute value of the whole ordered Pfaffian after the odd integration. In particular division is allowed for **all sufficiently small** $t>0$, and $Z/Z_{\rm abs}\to1$. The signed vacuum in (3) has a positive power error by [Soft expansion (5)](soft_expansion.md). The formula gives the mixed law, including the relative weights in the event of ties. The exponent alone is
$$
                 \max_{T'\text{ passing (1) of Counting}}
                                      \{h+2b(T')\} .
$$
For example with $SU(N)$ and $f$ defining pairs it is $N-p-1+2p(f-p)$ with $p=\lfloor f/2\rfloor$ for $f<2N-2$, and $2(N f-N^2+1)$ otherwise.

At this fixed cutoff the leading scalar radius satisfies
$$
             \frac t2\sum_x |v_x|^2\ \Longrightarrow\
                       \operatorname{Gamma}(m/2,1)                 \tag{4}
$$
when $m>0$, for both the signed normalized measure and the absolute one. The signed convergence is against bounded continuous tests, with convergence of all fixed moments. For the trivial case with no scalar or algebra directions use point mass at zero. If the Lie algebra vanishes but matter remains, the same formula (3) uses the generic finite stabilizer and the ordinary finite-group quotient.

## 2. A chart on the lattice, with curved scalar directions

Use a compact patch in $\mathcal M$. There are smooth local representatives $q$ with a common stabilizer $H$ by the regular slice description. At $q$ split the scalar space orthogonally into
$$
                T_q^{\rm orb}\oplus N_q\oplus R_q ,
      \qquad T_q^{\rm orb}=\operatorname{im}L_q,\quad
                         R_q=(\ker D_q)^\perp .
$$
The real dimensions are $k,m,l$. Use moving orthonormal frames on a sufficiently small patch. The fixed normal slice through $q$ has its nearby zeros given by
$$
                   f_q(u)=q+u+r_q(u),\qquad
       u\in N_q,\quad r_q(u)\in R_q,\quad r_q(0)=d r_q(0)=0 .
$$
The implicit function theorem on the zero manifold gives this graph smoothly in $q$. The map is $H$-equivariant. In particular all its values are fixed by $H$. The modulus section itself need not be horizontal away from one point; its derivative projected to $N_q$ is an isometry from the quotient metric at each point.

Choose local lifts $g_x$ of frames in $G/H$ and use the following coordinates, with $u_0=0$ at the root:
$$
 \begin{aligned}
        v_x&=g_x\big(s f_q(u_x/s)+b_x/s\big),
                                   & b_x&\in R_q,\\
        U_e&=g_x\exp(X_e/s)\,h_e\,g_y^{-1},
                            & X_e&\in\mathfrak h^\perp,\quad h_e\in H
                                  \quad(e=(x,y)).
 \end{aligned}                                                     \tag{5}
$$
Thus the other offsets $u_x\in N_q$ are unrestricted on bounded sets as $s$ grows. We use the graph here because replacing it by its tangent alone would leave a quadratic shift in the site normal law. The $b_x$ in (5) are real variables unrelated to the integer $b$ in (1).

To justify covering by (5), [Hyper bound (8)](hyper_bound.md) first permits restriction to regular patches near $v_{\rm root}/s$, with bounded transported offsets, chord displacements and $|F(v_x)|$. In these patches the nearest slice and quotient projections are smooth uniformly on smaller tubes. At the root use the normal tubular projection onto the regular zero manifold and a group lift of its point. At subsequent sites use the fixed slice through the same $q$. The unscaled transverse errors from the graph are $O(1/s)$ by the lower bound for $D_q$ on $R_q$, compactness and homogeneity of $F$. The offsets are bounded, and the bond displacements imply distance $O(1/s)$ of the relative links to $H$ by the corresponding bound for $L_q$ off $\mathfrak h$. This gives bounded $u_x,b_x,X_e$ in (5). Covers and partitions of unity may be chosen on the quotient and on the compact homogeneous frames. Ambiguities of lifts act by $H$ and preserve the measures. This construction accounts for the whole leading contribution by the uniform tail bounds.

The leading volume factors in (5), outside the original scalar normalization, are
$$
 \begin{array}{c|l}
    \text{coordinate}&\text{factor besides the indicated Euclidean volumes}\\ \hline
    q & s^m\,d{\rm vol}(q)\\
    \text{site orbit}&s^k J(L_q)\,(\operatorname{vol}G/\operatorname{vol}H)\\
    \text{site normal}&s^{-l}\\
    \text{link}&s^{-k}\,(\operatorname{vol}H/\operatorname{vol}G).
 \end{array}                                                       \tag{6}
$$
Here use probability measure on the frames and on $h_e$. To see the first line project the derivative of the section at the root off the orbit columns. The orthogonal block is the quotient metric and the orbit columns have volume $J(L_q)$. At the other sites $q$ is already fixed, so its derivatives lie below that block in the volume calculation. The graph derivative on the offsets tends to the identity. The link factors follow by Haar tubular coordinates at the subgroup. In particular the total power in (6) is $s^{m-(3k+l)V}$. There is no additional division by a normalizer when $q$ is already a quotient coordinate.

The positive mass, bond and quartic costs tend respectively to
$$
        \frac V2|q|^2,\qquad
        \frac12\sum_e\big(|L_q X_e|^2+|u_y-u_x|^2\big),\qquad
        \frac{g^2}2\sum_x|D_q b_x|^2 .                              \tag{7}
$$
For bonds the two first-order terms are orthogonal and $H$ fixes every $u_x$. For the last term expand the equation at the exact zero $f_q(u_x/s)$. Thus the normal and link Gaussian integrals give per site
$$
      (2\pi)^{l/2}g^{-l}J(D_q)^{-1},\qquad
                             (2\pi)^{2k}J(L_q)^{-4} .              \tag{8}
$$
The rooted offset integral is $(2\pi)^{m(V-1)/2}\tau_\Lambda^{-m/2}$.

## 3. Spinor saturation without a real normal basis

In (5) rotate all odd variables by the site frames. The determinant factors are one due to the spin multiplicity. At each site use coordinates $(\eta,L)$ on the unscaled odd variables, and apply [Summed density (1)](summed_density.md) at fixed $L$ for the vacuum. The scalar vertex is in $L$ only. It contributes the symmetric matrix $Y$ of [Hyper bound (3)](hyper_bound.md) with its two chiralities. For the positive chirality choose a unitary color basis of the kernel of $Y(q)$ and its orthogonal complement. On the negative chirality choose its conjugate. Make the kernel basis change wholly inside the **real fixed block complexified** in (1). On the other real isotypes no kernel occurs. The two conjugate spin halves have combined Jacobian one. Write $L_\parallel$ for the $a$ light colors and $L_\perp$ for the $b$ others in this convention.

Rescale the heavy $L_\perp$ coordinates by $s^{-1/2}$ by congruence. The ordered integral supplies the factor $s^{2bV}=s^{(3k+l)V}$. The only surviving use of $L_\perp$ is in its site vertex at $q$. In particular it is set to zero in the other factors. Terms with one heavy slot and one light slot in the subleading scalar offsets vanish by the rescaling. For a light-to-light term one also needs
$$
              P^T Y(\dot q)P=0\qquad(\dot q\in N_q),              \tag{9}
$$
where $P$ is the positive-chirality kernel frame. In fact along the regular graph $Y(f_q(u))$ has constant rank: the orbit and normal ranks are constant, so use Hyper bound (5). Differentiate $P(u)^T Y(f_q(u))P(u)=0$ in a smooth frame of that kernel. The two differentiated frames vanish from this equation, proving (9) by real linearity. This removes every bounded offset from the light vertex. The argument does not require a simultaneous diagonalization of the vertices at different sites.

Diagonalizing the heavy symmetric matrix by unitary congruence with conjugate negative half shows that its surviving Pfaffian per site is $(-1)^b J(Y(q))^2$. Indeed a single nonnegative diagonal color mass $a'$ gives $\operatorname{Pf}(a'C_4)=-(a')^2$. Grouping four-spin packets changes no sign: passing from spin-major to color-major order has sign $(-1)^{6\binom m2}=1$ for any color count $m$. The full sign is positive since $V$ is even. By Hyper bound (5) the heavy coefficient is therefore
$$
               \big((g/2)^{3k+l} J(L_q)^3 J(D_q)\big)^V .          \tag{10}
$$
The same coefficient arises if a singular $1-D_B$ forces zero in the remaining vacuum factor; (10) is just the heavy vertex integral.

At the residual links $h_e$ the summed exterior density splits into the fixed and orthogonal real isotypes. The nonfixed isotypes have $L=0$, giving their complementary Pfaffian. On the fixed color block $D_0=D_{\mathbf1}$ and $1-D_0$ are invertible on the even AP box. Its polynomial is
$$
       \mathcal B_0(L)=\widetilde p_{\mathbf1}^{\,j}
                           \exp\big(L^T C D_0(1-D_0)^{-1}L/2\big)
$$
for $j$ fixed real colors. The operator $D_0(1-D_0)^{-1}$ anticommutes with chirality by the Ginsparg-Wilson identity. The exponent is invariant under the positive unitary and negative conjugate transformation above, since its two spin entries have opposite chirality. Set the heavy coordinates to zero there and integrate the light ones. This gives $p_0^a$ and a factor $\widetilde p_{\mathbf1}$ for every heavy fixed color, so that the net residual coefficient is
$$
                          p_0^a\,\widetilde p_B(h).                 \tag{11}
$$
The chiral change is on the summed **polynomial** at the residual links. A chiral redefinition directly on the original $CD_0$ kinetic form would generally fail.

Now (6), (8) and (10) cancel every $J(L_q)$ and $J(D_q)$. The $g$ power is $3k$ per site. The power of $2\pi$ after the scalar normalization is $(-2nV+lV+4kV+m(V-1))/2=(3kV-m)/2$. Equations (7), (10) and (11) give (2)–(3), first on compact patches and then by the exhaustion of Hyper bound. The pointwise limiting vacuum integrand is nonnegative also on the singular spin sectors: $1-D_B$ has the same circle form with reversed polar sign, so [Regulator (4)](regulator.md) applies. At the trivial field the two Pfaffians are positive. Thus a neighborhood with positive weight in every regular patch proves positivity. The same proof with the absolute value gives the same answer, since the rescaled factors converge at every point and the prior bound was absolute. The cone dilation preserves all isotropy types and the quotient metric scales in length by the dilation. Hence the radial law of $V|q|^2/2$ in (3) is exactly (4), including with the different constant factors on different branches.

## 4. What is measured by the limit

For bounded continuous gauge readings and polynomials in the scaled scalars, sample $q$ with the normalized weight (3). Conditionally sample the $H$ links in (2) with their specified factor and the site frames with their probability law. Use $v_x/s=g_x q$ and $U_e=g_x h_e g_y^{-1}$. Bounded continuous tests of the normal variables on a regular patch also have the independent conditional laws from (7). Frame-dependent readings must use the appropriate transition on overlaps.

For any fixed ordered spinor marks with bounded coefficients use the following prescription **before** the residual gauge and modulus integration. Keep the determinant factor (10) and replace (11) by the marked residual value. To calculate it, form the summed polynomial with the original insertions using [Summed density (2)](summed_density.md) in the residual site frames. Put $\chi=L-\eta$ as needed. Apply its differential operators *before* setting heavy $L$ to zero or changing to a kernel basis. Rotate the resulting $L$ polynomial as in section 3, set $L_\perp=0$, and integrate $L_\parallel$ in its usual order. Restore the laboratory frames for the marks. The unmarked value of this procedure is (11), so it replaces that factor once. It never divides by $\widetilde p_B$. Terms containing a marked heavy $L$ after ordering vanish by the same scaling. The proof is exactly the fixed-coefficient congruence in section 3 with the augmented bounds in Hyper bound. In particular a marked principal spinor need **not** vanish because it is in a massive vertex direction.

The three basic examples give direct checks of the formula.

* With no charged hypermultiplets one recovers [Extended mass (2)](extended_mass.md) for two scalars: $m=2r$, $l=k$, $a=2r$ and $B$ consists of two copies of the broken adjoint. The ordinary quotient volume in (3) gives the common Weyl division.
* For $U(1)$ and one charge-one full hypermultiplet, $m=2$, $h=1$, $k=0$, $l=4$. The residual factor contains the complementary Pfaffian of the two real charged colors. The vector pair is free in its spin part, but the residual gauge weight still detects charged holonomies.
* For $SU(2)$ and two defining pairs, $m=4$, $h=0$, $k=3$, $l=15$ and $a=2$. The leading branch fully breaks the group; the Coulomb branch has dimension two. The heavy multiplicity is $b=12$ and its Pfaffian contributes $s^{24V}$. The ordinary quotient volume includes all leading components.

The [rank checks](check_hyper_branches.py) and [finite-box checks](check_hyper_mass.py) test cancellations and orientation. The use of the overlap measure at finite lattice spacing and the limit $t\downarrow0$ are essential here. This calculation alone establishes neither a finite-squark vacuum at $t=0$ nor an interacting charged continuum theory.
