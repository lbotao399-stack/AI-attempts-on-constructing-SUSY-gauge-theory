# An unpinned sequence with eight or sixteen supercharges

Consider the theories of [Extended mass](extended_mass.md) for any compact Lie group $G$, including the three-adjoint superpotential for $\mathcal N=4$. Use **either** of its two vertices. First let the soft mass tend to zero at fixed cutoff, as there. Then take
$$
      n\text{ even},\quad V=n^4,\quad a\to0,\quad
      L=na\to\infty,\qquad g>0,\quad g^2 n^4\to0 .                 \tag{1}
$$
For example $a=n^{-1/2},\ g=n^{-3}$. There is also a single diagonal of the original normalized integrals with these $n,a,g$ and suitably small $t>0$. We prove convergence of the centered elementary Cartan correlations, the residual source exponential and its weak BV differential after the explicit subtraction of the large gauge parameter. The limiting extended multiplets are **free**. The proof neither assumes nor establishes the existence of a nonabelian interacting extended theory at finite physical scalar expectation.

## 1. Fields and result

Write $r=\dim T$ for a maximal torus of $G^0$ and use the inherited metric. Start in [Moving modulus](extended_moduli.md) with the root differences $u_x$ and root value $s q$, $s=t^{-1/2}$. For a site cochain denote its arithmetic mean by an overline. Keep
$$
        u'_x=u_x-\bar u,\qquad
        \widehat q=\sqrt V(q+\bar u/s) .                             \tag{2}
$$
Work on a regular chart with the indicated light projection and cutoff. All statements about sources will first be local on this set. The continuum-normalized entries in the chart are
$$
  X_I(x)=a^{-1} b_I(u'_x),\qquad
  \Psi(x)=a^{-3/2}\Psi_{\rm lat,x},\qquad
  \Xi(x)=a^{-3/2}\chi_x/\sqrt2,\qquad
  F_{\mu\nu}(x)=\frac{\log h_{x,\mu\nu}}{g a^2} .                    \tag{3}
$$
Here $b_I$ is the complex internal coordinate convention of Moving modulus, $\Psi_{\rm lat}=\eta/\sqrt2$, and $h_{x,\mu\nu}$ is the positively based plaquette in $H=Z_G(T)$. Use a smooth single-face cutoff to extend the $\log$ by zero outside a small chart, equal to the logarithm throughout the smaller chart used in [Cartan comparison](extended_cartan.md). The clover of Extended lattice (1), divided by $a^2$, has the same distributional limit.

Use products of independently smeared fields of (3), with smooth compactly supported tests, measure $a^4$ per site, and any fixed number of lattice derivatives in physical units. Transfer those derivatives to the smears. Put their supports in the interior, receding from the cuts. Keep any fixed smooth bounded modulus tests on regular patches. We can also take bounded Weyl-invariant functions of the limiting modulus by approximation in its Gaussian law. The modulus $\widehat q$ has the standard real Gaussian law on $\mathfrak t^p$ on the cover. Independently, the other fields have the following limit, with one copy per orthonormal Cartan generator:
$$
 \begin{aligned}
 X_I X_J &: g_{IJ}\,\mathcal G,&
 \Psi^i(\Psi^j)^T &: \delta^{ij}\slashed\partial\mathcal G\,C^{-1},&
 \Xi &: 0,\\
 F F &: d\,\mathcal G\,d^*,&
                  \mathcal G(x)&=\frac{1}{4\pi^2|x|^2}.
 \end{aligned}                                                     \tag{4}
$$
The curvature formula is the operator on two-form tests, with positive orientations counted once. Cross covariances of different rows are zero. All other moments follow by graded Wick expansion. Invariant readings use the **simultaneous** $\mathcal W_G=N_G(T)/H$ action on the modulus and the fields. The groups outside the torus in $H$ act trivially on all these colors.

Set $F_{\mu I}=\partial_\mu X_I$, $F_{IJ}=0$. Use $T_A,V^A,M$ from [Clifford (2)](extended_clifford.md) at a constant commuting spinor $\zeta$ with sixteen or eight components, $\beta^\mu$ four odd translations and $c$ a smooth compactly supported odd abelian gauge ghost. We get the following linear field law and source:
$$
 \begin{aligned}
       {\sf s} A_\mu&=-\partial_\mu c+T_\mu\Psi+
                                           \beta^\nu F_{\nu\mu},\\
       {\sf s} X_I&=T_I\Psi+\beta^\nu\partial_\nu X_I,\\
       {\sf s}\Psi&=\tfrac12 t^{AB}\zeta F_{AB}
                                      +\beta^\nu\partial_\nu\Psi,\\
       {\sf s}c&=V^I X_I+\beta^\mu T_\mu\Psi
                            -\tfrac12\beta^\mu\beta^\nu F_{\mu\nu},\\
       {\sf s}\beta^\mu&=V^\mu,\qquad
       {\sf s}\zeta={\sf s}\widehat q={\sf s}\Xi=0,\\
       H_\infty &=\sum_i(-1)^{p_i}q_i^*{\sf s}q^i
                            +\tfrac12\int\theta^T M(\zeta)\theta .
 \end{aligned}                                                     \tag{5}
$$
Here $A^*$ tests the link velocity, $F=dA$, $\theta$ is the even principal spinor antifield, and local pairings are integrated. Only $F$ is used as a gauge field in physical observables. In particular this formula does not assert that bare logarithms of individual compact links converge as potentials. For the weak trace defined in section 4, the global sources satisfy
$$
          \boxed{\qquad \Delta_\infty(\rho_\infty e^{H_\infty})=0 .\qquad}  \tag{6}
$$
Here $\rho_\infty$ means (4) with its passive modulus law. There is no integration of the formal ghosts. All assertions hold coefficientwise, allowing any fixed number of smooth independent antifield smears. We explain below how the microscopic $c^*$ term and its moving-background contact pass to (5)–(6).

## 2. The zero mode and the subtraction

At fixed $n,a,g$ make the actual base change (2) and its odd cotangent lift. Its ordinary Jacobian is constant. The map from rooted $u$ to $u'$ is invertible onto the mean-zero space, $u_x=u'_x-u'_0$. In particular $\bar u=-u'_0$. Include the $\bar u/s$ shear in the modulus coordinate **before** taking the cotangent lift. Subtract, in place of $K_s$ in [Moving modulus (2)](extended_moduli.md),
$$
 \begin{split}
   K'_s&=-\frac{g s}{\sqrt V}
          \sum_x\langle c^*_{H,x},V_x^I b_I(\widehat q)\rangle
          =K_s-g\sum_x\langle c^*_{H,x},V_x^I b_I(\bar u)\rangle,\\
   C'_*&=-g\sum_x\langle c^*_{H,x},V_x^I\overline{f_I}\rangle .
 \end{split}                                                       \tag{7}
$$
Here $f_I$ is Moving modulus (1) and all ghost variables in (7) are still in lattice units. Thus the residual law on $u'$ has the **centered** velocity $f_x-\bar f$, and the residual gauge row has $b_I(u'_x)$ in place of $b_I(u_x)$. At leading order the modulus has zero velocity. At the next order the exact projected density with $e^{-K'_s}$ included has
$$
            \frac{s}{\sqrt V}\partial_{\widehat q^*}^L J'_s
                 =\overline{f^{\rm real}}\, J'_*+O(s^{-1})
$$
on every fixed compact regular cutoff. Indeed the root contribution from Moving modulus (7) is $f^{\rm real}_0$ and the mean of the other velocities supplies $\overline{f^{\rm real}}-f^{\rm real}_0$. This is also a direct check of the transformation of the dual scalar coordinate. The inserted factor $e^{K_s-K'_s}$ uses only a linear function of the offsets at each $c^*$ order. It is covered by the polynomially weighted estimates there. The transformed cutoff converges with the same fixed-box rate, by this linear change, Taylor expansion on a slightly larger chart and the Gaussian offset bound.

The product rule of Moving modulus (3) now yields $\Delta_*J'_*+C'_*J'_*$ as the leading projected defect after removing the link term $B'_s J'_s$, formed from $K'_s$ with the **actual** $J'_s$. For the rigid problem here $B'_s=0$. In particular replacing the contact by zero at fixed volume on account of rigid ghosts would be incorrect. All formulae here refer to the **normalized** readings on dividing by the full vacuum as in Extended mass (3). The full vacuum has no external-source dependence. The chart cutoff is in the numerator.

For the remaining limit put
$$
 \begin{aligned}
   z_{\rm lat}&=a^{-1/2}\zeta,&
   \tau_{\rm lat}&=a^{-1}\beta,&
   c_H&=g c,&
   c_H^*&=a^4 c^*/g,\\
   h^*_{\rm lat}&=(a^3/g) A^*,&
   (u')^*_{\rm lat}&=a^3(X^*_{\rm real}-\overline{X^*_{\rm real}}),&
   \theta_{\rm lat}&=a^{5/2}\theta .
 \end{aligned}                                                     \tag{8}
$$
Use translation to the identity for $h^*$, the pullback by $b$ for the real scalar dual, the same physical pairing for $\Xi$, and inverse coordinate changes on rigid ghost duals. All right hand local sources are evaluated on smooth compact tests. Thus the antibracket pairings use $a^4$ sums in physical units. The quadratic term has factor $a^5 a^{-1}=a^4$, giving the coefficient in (5). For the gauge row, $s c_H/g$ uses $a^{-1}V^I b_I(u')$, $(\beta/a) T(\zeta/\sqrt a)\Psi_{\rm lat}$ and the clover with factor $a^{-2}$. These are exactly the three indicated terms in the limit.

On $H$ the torus acts centrally. In the invariant tangent of a link the gauge term divided by $ag$ is the negative forward difference of $c$ in physical units. The other two terms after that division are the arithmetic endpoint average of $T_\mu\Psi$ and $\beta^\nu F^{\rm clover,phys}_{\nu\mu}$. Their weak limits are the first line of (5). The signed central derivatives on spinors and the ordinary ones on scalars likewise give the two indicated translation terms. On the support of each fixed local smear no seam term occurs for large $L$.

## 3. Convergence of the currents linear in the fields and of the measure

The fixed-cutoff factorization in Moving modulus gives the centered real scalar covariance of the periodic graph Laplacian with its constant removed. This follows from the anchored gradient Gaussian by the change in (2). It is independent of the Gaussian $\widehat q$. In physical momentum $p$ the scalar multiplier $a^2/(4\sum_\mu\sin^2(ap_\mu/2))$ is bounded by $C|p|^{-2}$ off zero. The AP principal spinor multiplier is $-(a/2)D(ap)^{-1}C^{-1}$, bounded by $C|p|^{-1}$ in the centered zone by [Holonomy section 1](holonomy.md). Its limit is $i\gamma_\mu p_\mu |p|^{-2}C^{-1}$. The algebraic spinor covariance has size $O(a)$ in these units and is separate. The low shells for the first two estimates cost $O(\epsilon^2)$ and $O(\epsilon^3)$ for $|p|<\epsilon$. The dual tests have rapid decay uniformly on the centered zone by summation by parts or periodization of their Fourier transforms. This proves the matter rows of (4) for all the stated smears.

In these coordinates $\overline{f_I}/a$ for a rigid ghost is just the mean of $T_I(\zeta)\Psi$ on the fundamental box, since the scalar differences sum to zero. The norm of the averaging test in physical $L^2$ is $L^{-2}$. The physical inverse skew multiplier has operator norm $O(L)$ on the whole AP box. A contraction of this mean against a smooth test is therefore $O(L^{-1})$ and against another such mean $O(L^{-3})$. This estimate does not require the coefficient of the mean to be smooth across a cut. The same bounds apply after transferring derivatives of external letters to their smears. In particular by (7)–(8),
$$
         C'_*=-\sum_x a^4\langle c^*(x),V^I(\zeta)
                                                \overline{f_I}/a\rangle
                                  \longrightarrow 0                \tag{9}
$$
in every weak coefficient used here. This is the disappearance of a finite-volume term by an infrared estimate. The projection on the scalar variations disappears by the same estimate.

For gauge fields apply [Cartan comparison (3)](extended_cartan.md). A curvature smear on the exact sheet is a linear form in the standard Gaussian coordinates there, with coefficients $a^2 f(ax)$ of bounded Euclidean norm. Hence all such products converge to the Gaussian products with error $O(g^2 n^4)$ in this comparison. The projection onto exact two-forms has symbol
$$
              \frac{q\wedge\iota_{\bar q}}{|q|^2},
            \qquad q_\mu=e^{iap_\mu}-1,\quad p\ne0 ,
$$
with zero at zero. Its norm is at most one and the same Fourier proof gives $d\mathcal Gd^*$ in (4). On a small chart the clover is the four-point average of the corresponding plaquette logarithms with an error bounded in physical units by
$$
                  C g^2 a^{-2}\sum_{\text{four faces}}|Y/g|^3 ,
                         \qquad Y=\log h_p .
$$
Indeed projection of the odd matrix difference has the identity as differential, with no quadratic term. Conjugating a small toral plaquette does nothing in $H$. The corresponding smeared error in each fixed $L^j$ is $O_j(g^2 a^{-2})$ by the bounded single-face moments of Cartan comparison and the triangle inequality. It vanishes since $1/a\le n$ eventually. The average of the four shifted tests tends to the same test in the smooth topology. All fixed differences can be moved to tests first. Every fixed power lost on a bad chart in these estimates is polynomial in $n,g^{-1}$ and hence absorbed by the exponential bound there.

The surviving terms in each coefficient of the source exponential now use only finitely many independent linear smears, their products and Riemann sums of fixed profiles, with the small errors just estimated. No interaction is left between the three Gaussian blocks. This proves the asserted convergence of the source coefficients including (9).

## 4. The weak master differential

At fixed formal order multiply the density by a polynomial in the independent smears of (3) and modulus tests, keeping external sources and their duals. In the divergence of the density move derivatives of **physical** coordinates onto that polynomial by graded integration by parts. Leave the antifield derivatives on the density and use [BV (1)](bv.md) for signs. Retain the ghost terms in $\Delta$ as formal derivatives. This defines the weak trace of (6), just as in [Principal continuum section 2](principal_continuum.md), with two extra points.

* In the link trace the left torus coordinates have zero Haar divergence and commute. The derivative of the plaquette logarithm in the small chart is exactly the oriented sum of the four link variations since the components act trivially. Pairing its derivative with the link row of (8) therefore gives the curl of the first row of (5) in the limit, by transferring differences to the test. The derivative of the chosen smooth extension outside that chart is bounded before scaling and costs only a polynomial as above. A physical test need never differentiate a holonomy or a choice of a longitudinal section. We use the logarithm for the differentiated curvature test. If clover is used instead, its differentiated error adds two powers of $g$ with a fixed number of neighboring fields. After a curl one may lose a further $a^{-1}$, still negligible under (1). For example a spinor at one site has pairings bounded by $C a^{-3/2}$ with any fixed smooth external spin test by the Fourier estimate of section 3 (in fact those pairings are bounded). A clover link velocity has absolute moments $O_j(a^{-2})$. Thus $O(g^2 a^{-3})$ suffices for the error with either velocity.
* The $\Delta_c$ term is a finite contraction. The derivative in $c^*$ selects the last field-dependent row of (5). It has no $c$ in it. The only derivative in $c$ then hits the inhomogeneous gauge part of the link source, giving the discrete divergence of $A^*$, a smooth test after summation by parts. There is no trace with an inverse gauge kinetic operator. The translation-ghost dual derivative selects $V$, and the translation derivative selects velocities or ghost terms at a fixed formal order. There is no spin-ghost dual dependence. These assertions refer to the divergence of the density, before multiplying by any formal spectator. If a spectator is placed inside the differential, use its product rule as well, with independent smooth smearings for base and dual variables.

The centered scalar, spin and remaining traces only have the contractions treated in section 3. The modulus derivative pairs with a velocity of order $s^{-1}$ at fixed cutoff, except for the term (7) already retained. This proves convergence of the weak traces of the projected microscopic defect with the stated subtraction. This method controls the total derivative even for the original complementary weight at zeros where its logarithmic derivative would be undefined.

To identify the limit, use the finite symmetric nonzero Fourier mode construction of [Extended abelian (6)](extended_abelian.md). Take the same mode set for the gauge ghost and potential, and perform the triangular ghost change
$$
                         c_0=c+\beta^\nu A_\nu
$$
with its odd cotangent lift. Here $c_0$ is the abelian ghost of the ordinary translation representative. The Berezinian is one and the quadratic spinor term is unchanged. [Classical (9)](extended_classical.md) in abelian units gives exactly (5). In these modes all right hand sides depend on the potential only through $F$, including the gauge-ghost row. The divergence along the longitudinal coordinates is zero even with the sources present, since their velocities and the whole density are independent of those coordinates. The identity descends by dropping that derivative, with the longitudinal link antifield still a possible external test. The remaining integrals use the ordinary transverse Gaussian, scalar Gaussian and invertible spinor modes. Thus (6) holds for their finite weak trace. The passive modulus density and $\Xi=0$ have no antifield dependence.

Take the mode bound to infinity and then the period to infinity in this auxiliary calculation. The same low-frequency estimates and test tails as in section 3 prove convergence of these contractions. Projecting away the constant mode of the smooth gauge ghost has no effect on its derivative. The finite $c,c^*$ contraction uses the orthogonal mode projector and converges by the same test estimates. This gives (6) for exactly the weak trace obtained from the AP microscopic boxes. The periodic Fourier calculation is used to evaluate the limiting identity. There is no exchange of the spin structure at finite microscopic spacing. No assertion about a trace on arbitrary coincident nonlinear composites follows from (6).

## 5. A diagonal and its physical space

For fixed $n,a,g$, choose smooth regular cutoffs in $\widehat q$ and use the microscopic projection in Moving modulus, with (2) and (7)–(8) already imposed. After normalizing by the full vacuum, its coefficient errors can be made arbitrarily small by taking $s$ sufficiently large. This follows from Moving modulus (3), (7) and [Extended mass (3)](extended_mass.md). Derivatives of the cutoff in the divergence have their own modulus velocity, as in section 4. Use a regular exhaustion with Gaussian mass of the discarded set tending to zero. This is possible because the root walls and the extra stabilizer loci are finite unions of proper linear subspaces in the cover. Keep the cutoff inside the density differential. On the limiting side the matter and gauge laws in this frame are independent of $\widehat q$, so all fixed moments above are controlled under this exhaustion.

At step $j$ impose the first $j$ coefficient orders and accuracies on the actual finite grid. One can impose them on each finite list of basis placements, dividing the error allowance by a bound on the total absolute coefficients needed for all such placements with bounded test seminorms. Bounds and grid sizes are fixed before the choice of $s_j$. Include the vacuum, all chart cutoffs used at this step and the corresponding derivatives, and take $s_j\ge j$ sufficiently large for the resulting total comparison error to be below $2^{-j}$. This constructs a diagonal with $t_j=s_j^{-2}$. The comparison also works with a filter scale $b=\sqrt{s}$ on the B branch. The soft choice need not be uniform in the lattice size. This is a statement about chart-supported readings of the original integration spaces, with a controlled exhaustion. We make no claim that a chosen frame is smooth through a wall.

In the limiting free field algebra (4) the local currents, Euclidean equation contact $M\delta$, and eight or sixteen real-supercharge algebra are those of [Extended abelian (1)–(5)](extended_abelian.md). Currents here are the indicated Gaussian Wick products on the limit. They are obtained by splitting their factors and taking the corresponding limit of independent smears. A coincident microscopic current would require its own estimate. If modulus functions are retained the space generated by all simultaneous invariant readings is
$$
   \left( L^2(\mathfrak t^p,d\gamma)
        \ \widehat\otimes\ \mathcal F_{\rm extended}^{(r)}
   \right)^{\mathcal W_G}.                                         \tag{10}
$$
Indeed the elementary Gaussian words generate the free space, regular modulus test functions are dense in the first factor and finite-group averaging maps a dense product span onto a dense invariant span. The currents sum the orthonormal colors. Their charges commute with this finite action and act trivially on the first factor. If one keeps only invariant words independent of the modulus, the first factor is replaced by constants. These two choices have different zero-energy multiplicities. In particular (10) does not assert a unique vacuum across moduli. For rank zero the field part is trivial. Flat holonomies may be used as bounded spectators in the gauge comparison, but are not physical generators of (10).

See [the finite checks](check_extended_continuum.py) for the centering and contact, exact-sheet projector, flux periods and Gaussian estimate.
