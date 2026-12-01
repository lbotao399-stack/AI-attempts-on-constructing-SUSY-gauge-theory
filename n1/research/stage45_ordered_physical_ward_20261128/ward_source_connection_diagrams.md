# The remaining composite-source diagrams in the transverse one-loop Ward reference

Use the local logarithmic transverse Gaussian expansion with all nonzero periodic gauge momenta and the actual antiperiodic Wilson propagator. Keep the complete original clovers, \(\chi,S_0,T_0\), both spin traces, and the central time difference at \(t=N/3\). In this **specified formal expansion** the remaining diagrams with clover vertices or with a clover attached to an interior interaction have size \(O_M(N^{-1}(1+\log N)^2)\) in the relative order-\(g^2\) coefficient of the Ward ratio, uniformly on \(|m|\le M/N\). Together with the [gauge-line estimates][gauge] and [gluino-line projection][gluino], this gives the full nonzero-mode formal coefficient
\[
 [g^2]_{\rm formal}\,\mathfrak m_N
       =\alpha_*+O_M\!\left(N^{-1}(1+\log N)^2\right).
 \tag{1}
\]
The coefficient is for the central nonzero-momentum Gaussian expansion with the original bare source vertices. It is not an extraction of a Taylor coefficient from the actual compact integral with all toron sectors. Those distinctions are specified below.

## Exact graph list and kernel conventions

Expand the original curvature divided by \(g\) as \(F_1+gF_2+g^2F_3\) and the original Wilson pair with
\[
 G_D=G_f-gG_fD_1G_f
  +g^2(G_fD_1G_fD_1G_f-G_fD_2G_f)
\]
to the required relative order. Here \(F_j\) are the actual Taylor coefficients of all four plaquette words in a plane, each with its original spin matrix. The gauge expansion has the Wilson cubic \(S_3\) at order \(g\), its quartic and squared cubic terms at order \(g^2\), and the complete Haar, Faddeev and sea terms. Their \(F_1F_1G_f\) contractions modifying only the gauge line are already in [the gauge-line proof][gauge]. The contractions of the internal \(D_1D_1\) or \(D_2\) gauge pair not meeting a clover are in [the gluino-line proof][gluino]. Scalar vacuum terms cancel in the normalized pair. A one-leg gauge tadpole is zero by global adjoint color covariance.

The connected source graphs that remain are as follows. Positions \(x,y\) are the two source centers, \(u,v\) are fermion-line interaction vertices, and \(w\) is a cubic gauge vertex. The displayed kernels allow bounded lattice offsets for the actual finite hopping and clover support. \(G\) is the free gauge covariance, \(S\) the free gluino covariance, and \(K\) a gauge covariance with one clover derivative. The cubic gauge vertex contributes one lattice difference on one of its three incident lines. All finite spin and color factors are kept in the coefficients.

| Source term | Connected kernels |
| --- | --- |
| \(F_2(x)F_2(y)\) | \(G(x-y)^2 S(x-y)\) |
| \(F_3(x)F_1(y)\) | one local tadpole at \(x\), one \(K(x-y)\), and \(S(x-y)\) |
| \(F_2(x)F_1(y)S_3\) | \(G(x-w)^2 K(w-y) S(x-y)\), with one extra difference at \(w\) |
| \(F_2(x)F_1(y)D_1\) | \(K(x-y) G(x-u) S(x-u) S(u-y)\) |
| \(F_1(x)F_1(y)D_2\) | \(K(x-u) S(x-u) K(y-u) S(u-y)\) |
| \(F_1(x)F_1(y)D_1D_1\) | \(S(x-u)K(y-u)S(u-v)K(x-v)S(v-y)\) |
| \(F_1(x)F_1(y)D_1S_3\) | \(S(x-u)S(u-y)G(u-w)K(x-w)K(y-w)\), with one extra difference at \(w\) |

Terms with exchanged source ends are included. An \(F_2\) tadpole with no remaining gauge field vanishes by color. In the two-\(D_1\) source connection, the pairing of each clover to its nearest fermion-line vertex is zero. At the first endpoint the fermion propagator is color diagonal and the vertex would have a repeated color \(L_a{}_{ab}=0\). The crossed pairing in the table is the remaining graph. All gauge cubic terms can be represented by one difference on an incident line, since the cubic Wilson action is a finite sum of the linear face curl times a quadratic face vertex. The table is obtained by the exhaustive gauge Wick pairings of these source, inverse and action Taylor terms.

## Coordinate estimates and the endpoint subtraction

On the thermal torus, for \(|m|\le M/N\), the free kernels satisfy
\[
 |\nabla^jG(x)|\le C_{M,j}\langle x\rangle^{-2-j},\qquad
 |\nabla^jS(x)|\le C_{M,j}\langle x\rangle^{-3-j}
 \tag{2}
\]
for each fixed number of finite differences, where \(\langle x\rangle=1+d_{\rm torus}(x,0)\). The same bounds hold on the infinite lattice at mass zero. On a fixed small fraction of the period box, the difference between a torus kernel and its infinite-lattice mass-zero value gains \(h=1/N\) and loses one decay power in (2). These facts follow by a periodic frequency partition into annuli of scale \(\rho\ge h\), plus the lowest shell. Gauge and fermion symbols have respectively orders \(-2,-1\) and the corresponding derivative bounds. On a shell, discrete or continuous summation by parts gives decay bounded by \(C_j\rho^{4-d_0+j}(1+\rho\,d)^{-K}\), with \(d_0=2,1\). Summing gives (2). For the torus difference from the infinite lattice at the same mass, periodize each smooth shell. The nonzero image contribution is bounded by \(C_K\rho^{4-d_0+j}(\rho N)^{-K}\) in a fixed small central box, with the antiperiodic time sign on each fermion image. The lowest shell is \(O(h^{4-d_0+j})\). Changing the infinite-lattice fermion mass from \(m\) to zero inserts \(-mG_mG_0\), an order-\(-2\) symbol times \(O_M(h)\). Its same annular bound gives the claimed one-power loss. These estimates are valid with finite offsets and any fixed number of link or time differences.

At the prescribed separation put \(R\asymp N\), below both time directions between \(x\) and \(y\). Split each internal vertex with a smooth cutoff for a ball of radius \(R/4\) about either endpoint, equal to one at radius \(R/8\), and the remaining part. The following endpoint terms alone can have a contribution of order \(R^{-6}\) before the spatial slice sum:
- The local \(F_3\) tadpole with its remaining long \(K\) and \(S\) evaluated at the source anchor.
- The graph \(F_2F_1S_3\) when \(w\) is near \(F_2\) and the cubic difference is on a short line. Its local kernel has decay degree five in four dimensions.
- The near-\(F_2\) cluster of \(F_2F_1D_1\), with local \(G S\) of degree five, and, in \(F_1F_1D_2\), the cluster near either source, with local \(K S\) of degree six.
- The same-end clusters of the crossed \(D_1D_1\) graph and of the \(D_1S_3\) graph when the cubic difference is local. In both cases the three local kernels have total degree nine in eight internal dimensions. Their individual degrees are at most four, and any degree-four endpoint edge is allowed the corresponding logarithm.

For each such cluster replace its two long factors by their value from the common source anchor to the other source, leaving its exact local spin-color tensor summed over the short kernels. This is the zero-external-momentum endpoint coefficient. Every cluster remainder costs one power of \(R^{-1}\), up to at most two logarithms, by the first moment of its local kernels. For example a degree-five single-vertex kernel has first moment \(O(1+\log R)\). For a triangle of local powers \(a,b,c<4\), on a shell of \(\max(|u|,|v|)\) at radius \(r\) the sum of \(\langle u\rangle^{-a}\langle u-v\rangle^{-b}\langle v\rangle^{-c}\) is \(O(r^{8-a-b-c})\). Fixing one vertex at radius comparable to \(r\) leaves two separated inverse powers in the other vertex. Splitting at a quarter of their separation gives \(O(r^{4-b-c})\) for that sum. A local exponent equal to four introduces at most one extra logarithm by the same split. Thus degree nine gives an \(O((1+\log R)^2)\) first-moment bound and an \(O(R^{-1}(1+\log R))\) tail. The derivative on a long line costs another \(R^{-1}\). A central time derivative of an endpoint cluster can always be taken on those long lines: when the time at the cluster's endpoint is varied, translate all its local summation variables along with that endpoint. The relative local cutoffs and kernels are preserved in the signed thermal lifts. Any antiperiodic sign from reindexing an internal fermion vertex occurs on both incident propagators and cancels, while the external fermion line keeps its prescribed sign. The difference of long derivatives after the subtraction uses the same first-moment bound. Hence the endpoint remainders have order \(R^{-7}(1+\log R)^2\) in value and \(R^{-8}(1+\log R)^2\) after a central time difference.

Here are the bounds off the endpoint clusters for the two-vertex graphs. In the crossed graph each vertex has two endpoint edges of degree three. If the vertices are near different ends, the internal fermion edge is long, and the two short sums have order \(R\) each. This gives \(R^{-9}R^2=R^{-7}\). If one is near and the other away from both ends, there are endpoint factors \(R^{-9}\), one short endpoint sum \(O(R)\), and one internal sum \(O(R)\). If both are away there are endpoint factors \(R^{-12}\) and an internal sum of order \(R^5\). In the \(D_1S_3\) graph the same endpoint exponents occur, with internal gauge exponent two instead of three. The extra cubic difference restores the lost power. When it is on an endpoint edge that may be short, that short sum is at most logarithmic instead of \(O(R)\); if it is on the internal edge, its sum loses one power of \(R\). If both vertices are near the same endpoint and the cubic difference is long, the local triangle has degree eight and supplies at most a logarithm, while the extra long power gives \(R^{-7}\). For the one-vertex \(F_2F_1S_3\) graph, a vertex near the \(F_1\) end has two long \(G\) factors and the long \(S\); the short clover factor has a logarithmic sum if it carries the extra difference, otherwise the extra difference is long. This gives \(R^{-7}(1+\log R)\). The other one-vertex graphs off their listed clusters follow directly from the long factors in the table and the short inverse-power sums \(\sum_{|u|\le R}\langle u\rangle^{-a}\). Thus all these regions are at most \(R^{-7}(1+\log R)^2\).

For a central time derivative in a non-endpoint region, translate whichever internal variables have the cutoff near the differentiated source. The short edges at that source are then unchanged. The derivative on a cutoff costs \(O(R^{-1})\). An additionally differentiated long edge also costs \(O(R^{-1})\). An internal edge connecting a translated vertex to an untranslated vertex can be short in a cutoff transition region. Its initial degree is at most three, so differentiating reduces its short sum \(O(R^{4-a})\) to \(O(R^{3-a})\), with one logarithm at degree four. This gives \(R^{-8}\) with at most the stated two logarithms. A cubic difference already on a short endpoint edge does not cause a degree-five differentiated short edge, because its nearby vertex is translated with that endpoint. All estimates use only finite support and retain the original field matrices.

The local endpoint coefficients may be replaced by their infinite-volume mass-zero sums with error \(O_M(h(1+\log N)^2)\). Indeed (2) gains \(h\) and loses only one power in each replaced kernel. The local degree-five or degree-nine sum then becomes at worst logarithmic, with another possible logarithm for the degree-four short edge. The omitted local tail beyond a fixed fraction of \(N\) is \(O(h(1+\log N))\). For localized \(F_3\) only a finite coincident covariance is involved. The replacement error multiplying the two long factors is therefore again \(O_M(N^{-7}(1+\log N)^2)\) and has the additional \(N^{-1}\) after the central time difference.

## Exact cancellation of the zero-external-momentum source tensor

The endpoint tensor is summed with its actual signs, not bounded in absolute value. It is a color-invariant spinor vertex with one external gauge angle and one external gluino. It therefore suffices to test those two colors in a common Cartan direction. Take a constant commuting Cartan link angle \(a\) in infinite volume, and a constant external Cartan spinor \(\xi\) at bare mass zero. The latter solves \(D_a\xi=0\) exactly. Introduce a symmetric hard momentum cutoff \(|q|>\epsilon\) on the single internal loop at this step, and take \(|a|\ll\epsilon\) until the derivatives have been taken. On that set both the ordinary transverse logarithmic slice and the covariant transverse slice are valid linear complements to the flat gauge directions.

The order-\(g\) normalized one-fermion source response on this background comes from
\[
 {\cal L}_{a,\epsilon}(\xi)=
 \mathbb E_\epsilon\left[
   F_2^a(v,v)\xi -F_1^a(v)G_aD_1^a(v)\xi
 \right].
 \tag{3}
\]
The spin matrix is the one for the chosen original clover spinor, including the current when appropriate. Formula (3) follows by expanding the actual source and the endpoint of the inverse fermion line, amputated on its constant external leg. A one-leg gauge mean would be constant Cartan by translation and stabilizer invariance, whose \(F_1^a\) is zero. A first vacuum or measure derivative cannot alter (3): any such linear source on the mean-zero loop fields vanishes by the same translation invariance.

The expectation in (3) is independent of the linear transverse complement chosen at the flat background. To see this, move one normal coordinate \(v\) to another by adding the linearized gauge direction induced by a site field \(\eta(v)\). The normalized Gaussian of the gauge Hessian is pushed forward exactly, because the Hessian vanishes on that direction and the linear Jacobian is constant. The variation of the linear fermion response is \([\eta,\xi]\), by the Wilson covariance identity \(D_1(d_a\eta)=[\eta,D_a]\) and \(D_a\xi=0\). All its modes are in the same hard momentum set. Perform the actual group gauge transformation, whose logarithmic link at second order has an additional quadratic term \(w(v)\) beyond \(a+g(v+d_a\eta)\). Gauge invariance of the full \(F\lambda\) source, together with \(F_0=0\), says that the difference of the two quadratic expressions in (3) is the negative of \(F_1^a(w(v))\xi\). The linear complement construction is translation and Cartan equivariant. Hence \(\mathbb E w(v)\) is constant Cartan and its linear curvature is zero. This proves independence of the expected source response for the two gauge complements.

The switch of link coordinates is a separate change with a nontrivial linear part. Let \(U_a=\exp(a)\) and let \(T_a=U_a^{-1}(d\exp)_a\) be the differential for right-multiplicative coordinates, an invertible map for small \(a\). The additive logarithmic curve and the right-multiplicative coordinate are related by
\[
 U_a^{-1}\exp(a+gv)
   =\exp\!\big(gT_av+g^2w_a(v,v)+O(g^3)\big).
\]
First push the normal Gaussian from the logarithmic slice to its image under \(T_a\). Since the flat action is stationary, the quadratic precision is exactly pulled back by \(T_a\), and the constant linear Jacobian cancels in the normalized Gaussian. Both the linear clover and the linear fermion response transform by this same \(T_a\). Only after this linear identification does the quadratic coordinate correction add \(F_1^{a,\mathrm{right}}(w_a(v,v))\xi\) to the quadratic one-fermion source. The map \(w_a\) is translation and Cartan equivariant, so its expected link value is constant Cartan. Its linear curvature is zero. The normalized expected source response is therefore unchanged under the coordinate change, and the gauge-direction argument applies to the image slice in these right coordinates.

In the covariant complement the charged Fourier propagators and vertices at constant \(a\) are the same functions of the shifted internal momentum \(q+\kappa a\) for \(\kappa=\pm1\). This follows by a local flat gauge transformation, and the external Cartan constant spinor is unchanged. The shifts preserve the full Brillouin integral; in midpoint coordinates the phase changes cancel between the contracted link factors. At fixed \(\epsilon\) and \(|a|\ll\epsilon\), differentiating the shifted integrand with respect to \(a_\mu\) at zero is therefore a signed \(q_\mu\)-derivative. Its integral outside the omitted ball is a boundary flux on \(|q|=\epsilon\). The integrand on this sphere is \(O(\epsilon^{-2})\), since the gauge covariance loses two powers and, in the fermionic term, the linear clover and internal Wilson inverse respectively gain and lose one. The surface area is \(O(\epsilon^3)\), so the cutoff derivative is \(O(\epsilon)\).

The cutoff may be removed in this first derivative also on the logarithmic slice. At \(a=0\) its normal precision has size of order \(|q|^2\) and its first background derivative is \(O(|q|)\), by the covariant face derivative and the smooth \(T_a\) factors. Its covariance and first derivative are therefore \(O(|q|^{-2})\) and \(O(|q|^{-3})\). The fermion inverse and its first derivative are \(O(|q|^{-1})\) and \(O(|q|^{-2})\). Background differentiation of a linear clover can lose its one momentum factor, and the quadratic clover and Wilson link vertices have bounded derivatives. Thus both integrands in (3) have first derivative \(O(|q|^{-3})\) on this slice as well, and the excluded derivative integral is \(O(\epsilon)\) in dimension four. The linear Gaussian and quadratic coordinate identities above hold for each cutoff before differentiating. Letting \(\epsilon\downarrow0\) gives zero for the full first derivative at \(a=0\). Adjoint color invariance also makes the zero-background one-fermion source value zero.

To identify this derivative with the endpoint constants, differentiate (3) once in the constant Cartan external link. Differentiating \(F_2^a\) gives the three soft-leg choices of the \(F_3\) tadpole. Differentiating its Gaussian covariance gives the cubic gauge insertion into its two short gauge lines. In the second term, differentiation of \(F_1^a\), \(G_a\), \(D_1^a\) and the Gaussian covariance gives, respectively, the \(F_2D_1\), crossed \(D_1D_1\), \(D_2\) and \(D_1S_3\) endpoint contributions in the table. The other \(D_1D_1\) ordering has the repeated endpoint color already described. There is no derivative of the constant external Cartan spinor, since it remains an exact zero mode at every flat background in this test. The left endpoint of a reversed fermion line has the corresponding transposed identity by \(D_W^T C=CD_W\), including its original ordered sign. These are the literal Taylor and inverse derivative rules with the same Wilson and clover normalizations, so the sum of the endpoint constants is zero. This cancellation is a gauge-invariance calculation for the composite source. A dimensional estimate for the individual graphs would leave the spurious power \(R^{-6}\).

## The formal coefficient and the compact obstacle

By the previous cancellation, every remaining connected source diagram, summed with its endpoint partners, is \(O_M(N^{-7}(1+\log N)^2)\) at separated points and \(O_M(N^{-8}(1+\log N)^2)\) after a central time difference. The spatial sink sum gains at most \(N^3\). The full canonical scaled \(c_i,s_i,\tau_i\) corrections are thus \(O_M((1+\log N)^2)\). The denominator of the ordered source ratio is uniformly positive on the physical mass window, with or without the compact harmonic addition at the two tree clovers by the [ordered continuum formulas][window]. Its ratio derivative is bounded. Projecting the diagrams and dividing by \(N\) proves their bound and (1). For the strictly central nonzero-mode Gaussian reference the tree clover covariance uses its neutral zero omission. One may also insert the compact ordered harmonic external pair in the linear self-energy comparison, but that does not provide the other harmonic diagrams in a compact expansion.

In the actual unconditioned compact law the finite-volume toron field is not a Gaussian constant gauge angle of width \(g\). Its small central action is exactly \(2VQ(p)\) of quartic degree. At constant toron \(p\) and nonzero-mode fluctuation \(gv\), expand the literal clover as
\[
 F=F_{\rm T}(p)+gL_p(v)+g^2 Q_p(v,v)+\cdots .
\]
After the canonical factor \(g^{-2}\) for its two appearances, the source gauge tensor contains the following orders before toron integration:
\[
 \frac{F_{\rm T}(x)F_{\rm T}(y)}{g^2},\qquad
 \frac{F_{\rm T}(x)L_p(y)+L_p(x)F_{\rm T}(y)}g,\qquad
 L_p(x)L_p(y)+F_{\rm T}(x)Q_p(y)+Q_p(x)F_{\rm T}(y).
\]
These products retain their original plane, spin and color rows. The middle expression vanishes under a centered normal Gaussian alone, but its product with the first odd normal-action term or the first inverse-fermion variation need not vanish. The first expression multiplies the second-order normal fermion and measure corrections, producing terms of the putative \(g^2\) order after the compact toron average. All three also contain the \(p\)-dependent normal Hessian and original Pfaffian minor. At nonsingular \(p\) this follows by ordinary inverse expansion. At singular \(p\) the same ordering is expressed by the Taylor coefficients of the finite polynomial source and has no background division. The outer noncentral flat part has its own twisted vertices and cannot be represented by the central Gaussian contractions alone.

There is also a scale distinction already in a radial model term. Let \(\lambda=4/g^2\), \(t=2V\lambda\) and let \(\mathfrak a\) be the [exact angular quartic integral][log], with \(\mathfrak a(\tau)=\mathfrak l\,\tau^{-3}+O(\tau^{-4})\). A smooth normal coefficient with an \(r^2\) radial factor produces
\[
 \int_0^\delta r^{13}\mathfrak a(t r^4)\,dr
 =\frac{\mathfrak l\delta^2}{2}t^{-3}
 +\frac{c_2}{4}t^{-7/2}+O_\delta(t^{-4}),
\quad
 c_2=\int_0^1\tau^{5/2}\mathfrak a(\tau)\,d\tau
    +\int_1^\infty\tau^{5/2}\big[\mathfrak a(\tau)-\mathfrak l\,\tau^{-3}\big]\,d\tau
    -2\mathfrak l .
\]
This is a direct substitution; both integrals defining \(c_2\) converge. Relative to the radial vacuum \(t^{-3}\log t\), the two terms have scales \(1/\log t\) and \(g/\log t\) at fixed period. The formula does not assign a nonzero net fractional term to the Ward ratio. It exhibits why cancellation of the first compact logarithmic term alone cannot justify a \(g^2\) Taylor extraction. The compact mixed source terms and their matching to the outer flat sector require control of these radial orders and their coefficients, uniformly as the period grows. The fixed-period results do not give that remainder or a denominator margin on the simultaneously shifted physical window.

The coordinate power bounds can be replayed with `python3 -I -B verify_ward_source_graph_degrees.py`. The replay enumerates the short and long sums for each nontrivial graph and checks the additional power after shifting the internal vertices at the differentiated source. The vanishing endpoint tensor follows from (3).

[gauge]: ward_pure_gauge_polarization.md
[gluino]: ward_self_energy_projection.md
[window]: ordered_ward_physical_window.md
[log]: fixed_period_compact_ward_log.md
