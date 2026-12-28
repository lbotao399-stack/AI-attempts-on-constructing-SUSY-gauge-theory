# Gauge ghosts, the collar and a sector test for weighted BV identities

This note computes a finite **quantum integration complex** for the actual compact variables. It answers two questions about the BV prescription. What survives elimination of gauge ghosts? When is a weighted scalar an exact integration-by-parts term if the primitive must also vanish to all orders on the zero collar? The answer to the second is one integral per gauge orbit of connected admissible components, even with matter and at arbitrary fermion rank. There are usually higher groups. Keeping the global supersymmetry ghost changes the graded answer in an explicit way.

This computation uses the [unintegrated density](regulator.md), [BV convention (1)](bv.md#1-conventions-density-and-gauge-sector) and [fermion contraction](sources.md). It works with smooth **weighted** coefficients. A primitive in this space need not be an original local polynomial times the original weight. We separate those two problems in section 6.

## 1. Spaces

Use $K=G^{V}$ for the site gauge group of a finite four-dimensional torus, $X=G^{4V}$ for the links, $m=4V\dim G$, and
$$
          \Omega=\{U\in X:W(U)>0\},\qquad A=X\setminus\Omega .
$$
Use a real scalar space $\mathbb R^b$ including both real coordinates of each complex field and the full even number $n$ of physical and algebraic odd coordinates $\lambda$. Either $b$ or $n$ may be zero. Equip the base with product Haar, ordinary Lebesgue with any fixed normalization and the chosen Berezin orientation. Antifields are polynomial with the signs of BV (1). Let $\mathcal B$ consist of multivectors with coefficients smooth on $X$, flat to every derivative on $A$, Schwartz in the scalar directions uniformly for each derivative, with the exterior $\lambda$ and symmetric $p=\lambda^*$ coefficients included. Take ghost number minus the total physical antifield degree. Denote physical divergence by $\Delta_0$. This gives a complex with differential of ghost number one.

These conditions include the original pure density and any fixed polynomial marked derivatives on the collar and the admitted overlap band. They include the SQCD density with $t>0$ and the nonresonant seam at $t=0$ for $\mathcal W=0$ in [boundary](boundary.md), with any polynomial insertions and smooth moving rows of polynomial growth with all derivatives. For the seam use the uniform coercive bound there. A polynomial derivative of a Gaussian tail is still Schwartz. If a different infrared construction gives only finitely many moments, the conclusions below require the stated Schwartz condition separately. Discontinuous rank tests can be paired with some of the resulting measures. Their distributional derivatives are outside this complex.

The vanishing to all orders follows directly from [regulator (1)](regulator.md#1-a-simultaneous-admissible-measure). At a zero of $w$, the nonnegative continuous integrand $f(k)f(h^{-1}k)$ vanishes for every $k$. At least one cap is then flat at its argument, including at equality in its defining bound. All derivatives of the integrand with respect to $h$ vanish too. A zero of $W$ has at least one such plaquette. The supported overlap and all its fixed derivatives have smooth extensions in a neighborhood of the closed support. No statement about continuing a polar sign through a gap closure off that neighborhood is needed.

Use two gauge complexes.

* The **relative** complex is $\mathcal B^K$ with $\Delta_0$. In ghost language impose $\iota_a=\partial^L_{c^a}=0$ on cochains as well as invariance. The simultaneous coefficient action rotates the fields and their cotangent sources.
* The **CE complex** also allows exterior polynomials in $c$, with no gauge ghost antifields as arguments. Its differential is $\Delta_0+d_g$ below. For disconnected groups take the component invariants of its cohomology, or impose the full simultaneous $K$ action on cochains. The two give the same answer with this prescription.

Both definitions follow by restriction of the lift. The full Hamiltonian still contains $c^*$. Dropping that Hamiltonian term would discard the ghost equation. The distinction is between external arguments of a cochain and the variables used to define its differential.

## 2. Site rotations and a uniform gauge contraction

Let $X_a$ be the action on multivectors of the $a$th infinitesimal site rotation, the cotangent lift with the pullback convention of [BV section 1](bv.md). A product orthonormal basis of $\mathfrak k$ has alternating structure constants $f_{ab}{}^c$, with $[X_a,X_b]=-f_{ab}{}^cX_c$. Write $\epsilon_a$ for left multiplication by $c^a$ and put
$$
 \begin{aligned}
 B_a&=f_{ab}{}^c\epsilon_b\iota_c,\qquad Y_a=X_a+B_a,\\
 d_g&=\sum_a\epsilon_a(X_a+B_a/2),\qquad
 d_g^\dagger=-\sum_a (X_a+B_a/2)\iota_a .
 \end{aligned}                                                               \tag{1}
$$
Indeed $d_gc^d=f_{ab}{}^d c^a c^b/2$ and $\{d_g,\iota_a\}=Y_a$. The ghost-free coefficients are differentiated by $c^a X_a$. The gauge lift $H_g$ has $\Delta H_g=(H_g,H_g)=0$. Thus $e^{-H_g}\Delta(e^{H_g} -)$ on the stated arguments is $\Delta_0+d_g$. Unimodularity and covariance of the divergence give $\{d_g,\Delta_0\}=0$. Here and throughout use the super tensor product, including signs on moving a ghost operator past a base differential.

Use any unitary coefficient norm, for example $L^2$ on the base times the exterior and homogeneous symmetric norms of fixed tensor degree with invariant frames. The adjoint in (1) follows from the skew actions and $\epsilon_a^\dagger=\iota_a$. We have
$$
 \begin{aligned}
 L_g&=d_gd_g^\dagger+d_g^\dagger d_g
                   =-\tfrac12\sum_a(X_a^2+Y_a^2),\\
 \ker L_g&=\{\text{coefficients fixed by }K^0\}
                              \otimes(\Lambda\mathfrak k^*)^{K^0}.             \tag{2}
 \end{aligned}
$$
For the first identity one can write $d_g^\dagger=-\tfrac12\sum_a\iota_a(X_a+Y_a)$ and use $[Y_a,d_g]=0$ and $[X_a,d_g]=-f_{ab}{}^c\epsilon_b X_c$. Commuting $\iota_a$ past $\epsilon_b$ in the remaining term gives the correction to $Y_a X_a$ in (2). The kernel follows from the sum of squared norms. Equivalently, invariance of the coefficients and of the diagonal pair forces the ghost tensor itself to be invariant.

Let $P$ be the orthogonal projection in (2). Then
$$
    k_g=d_g^\dagger L_g^{-1}(1-P),\quad
    \{\Delta_0+d_g,k_g\}=1-P,\qquad
           \|k_g\|_{2\to2}\le\sqrt{2/\lambda_G} .                              \tag{3}
$$
Here $\lambda_G$ is the first positive scalar Casimir of $G^0$ with the chosen metric. If the Lie algebra is zero there is no complement and use $k_g=0$. Indeed the two Casimirs commute, and each nontrivial product representation has eigenvalue at least $\lambda_G$ since product Casimirs add. The spectral decomposition into compact group types gives (3) from $\|d_g^\dagger v\|^2\le\langle v,L_g v\rangle$. The bound is independent of the number of sites, coefficients, ranks and stabilizers. It is a bound for the **gauge** homotopy alone. The physical divergence supercommutes with (1), and commutes with the two Casimirs. This proves the asserted total differential formula.

For precision on domains, the two commuting actions can be decomposed first by the coefficient Casimir, then by the diagonal Casimir within each type and the finite ghost factor. On smooth vectors the inverse on the complement preserves smoothness, flatness and scalar decay. One proof writes it as $\int_0^\infty(e^{-s L_g}-P)\,ds$. The heat maps are averages of compact rotations, first coefficient and then diagonal. On every smooth Schwartz seminorm they are uniformly bounded for $0<s\le1$ since the group is compact. For $s\ge1$ the heat densities on the compact connected group approach Haar exponentially in $L^1$ by the gap and square integrability at any positive time. The product of the two averages approaches the projection to the simultaneous invariants, which is $P$ since the Casimirs commute. Derivatives in $d_g^\dagger$ preserve this space. All operations are along compact orbits, so imposing component invariance by finite averaging after the calculation causes no difficulty.

The absence of stabilizer denominators is important. For example when all links are one and all fields zero, a diagonal copy of $G$ stabilizes the configuration. Formula (3) holds there too in the smooth sense. It removes the nontrivial gauge types and retains the invariant ghost tensors. It does not contract those tensors.


## 3. Computing the physical homology without entering the zero collar

For $r\ge0$ there is a natural identification
$$
 \boxed{\displaystyle
        H^{-r}(\mathcal B,\Delta_0)
                  \simeq H_c^{m-r}(\Omega;\mathbb C)
                  \simeq H_r(\Omega;\mathbb C).}                              \tag{4}
$$
All remaining degrees vanish. Here $H_c$ denotes compactly supported cohomology. In particular the answer for one adjoint Majorana, many paired quarks or the full auxiliary presentation is the same. These isomorphisms classify the weighted complex, not the values of the physical expectations.

**Eliminating the noncompact and odd fibers.** The unweighted flat contraction of [sources (1)–(2)](sources.md#1-what-is-resolved) with $A=0$ there projects the fermion pair to the oriented top word times its Berezin integral at $p=0$. The exponential and all interactions are already in the coefficients. The complement differential anticommutes with the homotopy. No division or constant rank is needed. The top word has even parity and determinant one under the given gauge action. The same result for the scalar coordinates follows by applying the one-dimensional divergence in succession. With unit integral Schwartz function $g$ on a real line, replace $f$ by $g\int f$ in degree zero. A primitive of the difference is the antifield times
$$
                   \int_{-\infty}^x\left(f(u)-g(u)\int_{\mathbb R} f(v)\,dv
                                                                   \right)du .
$$
On the positive tail use the negative integral to infinity. These formulas preserve every required type of estimate with finitely many additional decay powers, also for derivatives in the parameters. On the degree-one multivectors of that line this inverts the derivative of a Schwartz function. Apply the tensor homotopies with the previous projections in their ordered product, or iterate the quasi-isomorphisms. The section can be a radial Gaussian in the full scalar coordinates. Average a homotopy over the gauge group if needed for equivariance. Integrating first in the actual fields and then restoring the normalized top representative is a chain map even with link antifields present. The cohomology now only involves the links.

**Identifying the support space.** The link group embedded by $L$ is a compact real algebraic subgroup of a unitary group. One quick justification uses polynomial separation on the compact unitary group. For a point outside the subgroup, separate its right coset from the subgroup by a continuous right-invariant function and uniformly approximate by polynomials in entries and conjugates. Averaging the approximation on the right over the subgroup is still a polynomial and separates the two cosets. Subtract its identity value. The resulting zero equations cut out the subgroup, with a finite sublist by Noetherianity. It is a smooth compact Lie submanifold and hence a Nash manifold. Other finite representation matrices in (1) of the regulator are polynomial restrictions as well. Indeed the polynomial algebra of entries is dense by faithfulness, its finite tensor powers decompose into irreducibles, and a missing irreducible would give a nonzero matrix coefficient orthogonal to that dense span. This also works for disconnected groups.

The set $\{f>0\}$ is given by finitely many polynomial strict inequalities. The condition $w(h)>0$ is equivalent to the existence of $k$ with $f(k)>0$ and $f(h^{-1}k)>0$, by continuity and full Haar support. Projection of semialgebraic sets and the finite plaquette products show that $\Omega$ is an open semialgebraic subset of $X$. It need not be compact or connected. The same proof applies to finite unions of translated positive caps used for central quotients.

Contraction of a link $r$-vector with the product Haar volume, with the factor $(-1)^{r(r-1)/2}$ when the ordered contractions act in reverse order, sends $\Delta_0$ to the de Rham differential. In coordinates this follows by differentiating the coefficient times the density, just as in BV (1). Haar volume is a smooth nonvanishing volume in the left orientation. Thus the image is precisely the smooth forms on the compact $X$ flat on $A$. At this step we use the following established facts.

* Aizenbud and Gourevitch, [arXiv:0802.3305v2](https://arxiv.org/pdf/0802.3305v2), section 2.5, properties 1, 3 and 6, identify this space by extension by zero with Schwartz forms on $\Omega$. Theorem 3.1.1 identifies their complex by inclusion with compactly supported de Rham forms in the affine Nash case. The PDF SHA-256 is `8035dea8acfb24663cb5a136696af0cf9f50987f5945db3e7c100ac4c5e48cd3`.
* The same de Rham assertion for a general Nash manifold is Prelli, [arXiv:1202.3960v1](https://arxiv.org/pdf/1202.3960v1), Theorem 4.3(ii), PDF SHA-256 `c4e1c464baab5b392a92bfd5fcce4d8dd9690bcce33310e23ab24020f1facdde`.

This gives the first identification in (4). The second is Poincaré duality on the oriented open manifold. The groups are finite-dimensional by semialgebraic triangulation. Use the orientation by left frames on all components of $X$. In these frames the gauge action on each edge has determinant $\det\operatorname{Ad}(k_{\rm target})$. Each site occurs four times as a target, so the product is positive even for a disconnected group. This verifies equivariance of the identification on the full link system. Real scalar integrations use the usual densities. The induced action on (4) is by the component group since paths of gauge transformations give isotopies. One can also see this by contracting with the orbit vector in the Cartan homotopy formula, which preserves flatness along an invariant closed set.

## 4. The finite answer and its sector test

The two complexes in section 1 therefore have
$$
 \begin{aligned}
 H^{-r}_{\rm rel}
          &\simeq H_r(\Omega)^{\pi_0 K},\\
 H^l_{\rm CE}
          &\simeq
           \bigoplus_{p-r=l}
           \left[H_r(\Omega)\otimes(\Lambda^p\mathfrak k^*)^{K^0}
                                                         \right]^{\pi_0 K}.
 \end{aligned}                                                               \tag{5}
$$
Indeed use (3), then average any primitive of an invariant boundary to get an invariant primitive. The trivial connected action on the homology also shows surjectivity on invariant classes, for example by averaging compactly supported form representatives over the compact group. Connected averaging acts by identity on all periods, or by the preceding Cartan formula. The finite components use the ordinary finite average.

In particular let $B$ have ghost number zero in the relative complex. It is a gauge-invariant weighted function with all the physical fermions still present and with no antifields. For a union $D$ of components in **one** $\pi_0K$ orbit put
$$
                       I_D(B)=\int_D dU\int d\phi\,d\lambda\, B .
$$
Then
$$
               B=\Delta_0 J\quad\text{in }\mathcal B^K
                \quad\Longleftrightarrow\quad I_D(B)=0
                         \ \text{for every such orbit } D .                 \tag{6}
$$
The primitive $J$ has one physical antifield. Integrals are **undivided**. Necessity is integration by parts on the flat extension from each component. Sufficiency follows since the compact top cohomology of a connected oriented manifold is one-dimensional, measured by integration. On an orbit the integrals agree on each component by invariance and the orientation calculation, so the orbit sum tests that one dimension. The number of required tests is finite, also when a vacuum coefficient on a component happens to be zero. In the real compact groups of the regulator the dimensions of all connected pieces are the same. For a finite gauge group $m=0$ and the test reduces to one discrete sum per orbit.

Two applications clarify the test.

1. The weighted source equation for a divergence-free SUSY variation $Q$ has the primitive given by the linear lift of the vector field times the insertion and the density. With the signs of BV (2), $\Delta_0(H_Q\rho O)$ at antifield number zero is $Q(\rho O)$. If $O$ has open indices first contract or take the corresponding covariant coefficient version. Every sector obeys the same integrated identity. This does **not** make $Q\rho$ vanish as a density. For the collar it is essential that the primitive be smooth and flat there.
2. Even at a saturated zero, a top word can have a nonzero integral. Choose a smooth compactly supported unit mass bump in each of two different admissible component orbits, multiply by the scalar Gaussian of integral one and the full ordered top fermion word, then average over $K$. Their difference has total integral zero and is **not** a boundary in (6). A single vacuum number cannot certify the identity. This example is conditional only on having at least two such orbits, for which section 6 gives examples.

The distinction between the two lines of (5) is real. For instance a class of degree $-1$ from an admissible loop can combine with a central gauge ghost at degree one in the CE complex. Imposing relative gauge cochains removes that class at total degree zero. A quotient of ordinary ghost-free functions by the ideal generated by the pointwise Euler derivatives gives neither line of (5).


## 5. Adding the global supersymmetry and translation ghosts

Adjoin the four commuting $z$ and four odd $\tau$ of [BV (6)](bv.md#2-one-rigid-source-with-the-correct-seam). Allow power series in positive ghost order, polynomial in the physical antifields for each coefficient, with no ghost antifields as cochain arguments. Write the even lift as
$$
 H=H_g+H_\tau+J,\qquad H_\tau=-2\sum_\mu\tau_\mu^* v_\mu,\quad
           v_\mu=z^T C\gamma_\mu z,
$$
where $J$ is the **physical** lift of $Q_z+\tau P$ including the quadratic antifields of BV (7) and [matter (6)](matter_bv.md). All coefficients of $J$ are gauge invariant as a lift. The bare table has coefficients of polynomial growth in the scalar fields and smooth in the links. Multiplication by $e^{\pm J}$ stays inside the completed coefficient space, since $J$ has positive rigid ghost order. Put $d_\tau=2\sum_\mu v_\mu\partial^L_{\tau^\mu}$. On the CE complex
$$
      \boxed{\displaystyle
      \widehat{\mathcal D}B=e^{-H}\Delta(e^H B)
           =e^{-J}(\Delta_0+d_g+d_\tau)(e^J B).}                              \tag{7}
$$
On the relative complex omit $d_g$. In fact $H_g+H_\tau$ has zero master defect and the lift acts on the arguments of $e^J B$ by (1) and $d_\tau$. This proves (7) including every term that differentiates the physical lift with respect to the translation ghost. Its square is zero even when $\widehat{\mathcal D}\rho$ is nonzero.

Let $\mathcal K^q$ be the ghost-number $q$ cohomology of
$$
       \mathbb C[z]\otimes\Lambda(\tau),\qquad d_\tau\tau^\mu=2v_\mu .
$$
It is exactly the algebra calculated in [physical section 3](physical.md#3-all-ghost-degrees-on-a-vacuum). Indeed each $\gamma_\mu$ exchanges chiralities and the four $P_+^T C\gamma_\mu P_-$ blocks form a basis of the two-by-two matrices. Their invertible linear combination takes $2v_\mu$ to $x_i y_j$ for the two chiral halves $x,y$ of $z$. This uses no identification of the *physical* current normalization with its bare value. Formula (7) gives
$$
 H^l_{\rm CE,rigid}(\widehat{\mathcal D})
   \simeq\bigoplus_{p+q-r=l}
      \left[H_r(\Omega)\otimes(\Lambda^p\mathfrak k^*)^{K^0}
                        \right]^{\pi_0K}\otimes\mathcal K^q .                 \tag{8}
$$
For the relative answer take just $p=0$. To see this first undo the conjugation, then use (3)–(5). The last tensor calculation is over a field. One may split $d_\tau$ into finite pieces by the preserved weight $\deg z+2\deg\tau$, then use products of the splittings. After physical contraction $0\le r\le m$, so for any fixed total degree there are only finitely many surviving pieces. A representative of a tensor class is its divergence, CE and rigid representative multiplied by $e^{-J}$. Formula (8) computes a module of weighted insertions. Ordinary multiplication of two representatives does not commute with the second-order differential.

There is a potential pitfall here. For instance $e^{-J}\rho$ is a closed cochain for (7), since $\rho$ is invariant and has no antifields. Substituting that cochain for $\rho$ in the master equation cancels the prescribed physical lift. It changes the measured SUSY contact already at first order. The vanishing of a class in (8) therefore gives **no** permission to remove its primitive by an arbitrary local counterterm. For the actual master problem the lift, the zero-ghost source, the separated marks, their filtration and renormalization conditions must be preserved. Equations (6)–(8) isolate the algebraic part of this problem.


## 6. Flux sectors, holonomy and a classical obstruction

For the pure torus of rank $d_0$ use the diagonal faithful cap in [torus section 2](torus.md#2-exact-haar-reduction-including-magnetic-flux), on an even hypercube of side $N$, $V=N^4$. In raw orthonormal logarithm coordinates let $B$ be the open positivity set of the one-plaquette collar and $b_0=2\pi\sqrt2$ the period per coordinate. The cap is convex on its small chart. Its convolution has positivity set the difference of the open cap with itself, still convex. Write
$$
        \mathcal N=\{n\in(\mathbb Z^{d_0})^6:
                               b_0 n_{\mu\nu}/N^2\in B\text{ for each plane}\}.
$$
Then in this example
$$
          \dim H^{-r}_{\rm rel}=|\mathcal N|
                                         {d_0(V+3)\choose r}.                \tag{9}
$$
In (5) multiply the contribution of degree $p$ by $\binom{d_0 V}{p}$, and use (8) for the extra rigid factor. In particular for all sufficiently large $N$ there are multiple independent degree-zero tests since $B$ contains a ball about zero.

Indeed the real curvature coordinates of a given period are a convex open subset of the affine space of an exact cochain plus the constant representative. A necessary condition is membership of that constant in $B$ by averaging, and it is sufficient by the explicit compact lift in Torus. Over each such subset a section is given by that lift times the exponential of a fixed linear right inverse on the exact cochains. The remaining fiber is the kernel of the compact coboundary, the flat link group. To parametrize it, transport from one root along a spanning tree, keeping $V-1$ torus variables. After conjugation by those transports a flat word depends only on its based homotopy class after filling the elementary squares. The torus cell complex has fundamental group $\mathbb Z^4$, giving four additional free torus values. Conversely one can put the four values on four seams and adjust by the unique rooted site rotations restoring the chosen tree transports. All these maps are continuous. Thus each component is a product of a contractible set and a torus of dimension $d_0(V+3)$. This proves (9). The $V-1$ tree directions are retained in this complex of invariant multivectors. Identifying invariant forms with forms on an orbit space would give a different answer.

On the positive-weight locus consider instead the **classical** Koszul–Tate lowering part with field antifields sent to derivatives of $\log\rho$ and $c^*$ to the Noether rows. Already in this example acyclicity fails without additional relations. A constant diagonal gauge generator acts identically by zero, so the corresponding sum of ghost antifields is closed at antifield number two. A uniform shift of all link angles on one axis preserves every plaquette and the adjoint kernel, giving a closed field-antifield combination at number one. Neither is exact. To check, evaluate at identity links and zero fermions, where all Euler derivatives vanish by inversion symmetry and quadratic fermion order. Then project the link antifields to their constant harmonic mode, the ghost antifields to the diagonal and the other antifields to zero. The Noether row is a discrete gradient and has zero harmonic projection. This evaluation kills the image of the lowering derivation on every polynomial while the two cycles survive. This argument concerns the classical lowering complex alone. It explains the need to specify the complex when discussing exactness.

Finally (4) depends on the topology of the **full admitted set**, not just its index labels. An index constant on each component can fail to distinguish components. No identification of all nonabelian components, linear bound uniform in cutoff for a primitive in (6), or local continuum descent is part of this calculation. The gauge estimate (3) and the fermion bounds of [sources](sources.md) are the parts with explicit size control.
