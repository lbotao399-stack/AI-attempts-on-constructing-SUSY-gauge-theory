# Smooth adjoint sectors: the Wilson–Majorana sign and its least center-sheet cost

Human operator Li Botao. OpenAI Codex, Wilson-route researcher. On a cubic physical four-torus fix a smooth oriented real rank-three bundle with an \(SO(3)\) connection. Sample its parallel transports on the \(N^4\) lattice, in arbitrary vertex frames. Every adjoint edge admits two fundamental \(SU(2)\) lifts. Choose either on every edge, obtaining a genuine compact field of the original Wilson ensemble. Its continuum bundle need not admit a fundamental lift.

Write \(w_{ij}\in\{0,1\}\) for the evaluation of the second Stiefel–Whitney class of the real bundle on a coordinate two-torus in axes \(i,j\), with axes numbered \(0,1,2,3\). These six numbers specify the obstruction to lifting the \(SO(3)\) bundle to \(SU(2)\). At bare mass \(-b/\log N\), fixed \(b>0\), the sign of the original oriented thermal Wilson–Majorana Pfaffian, unpinned or with the original fixed-physical-resolution terminal pin, is exactly
$$
 (-1)^{w_{01}w_{23}+w_{02}w_{13}+w_{03}w_{12}}                       \tag{1}
$$
for every sufficiently large integer \(N\). It is independent of all fine edge-lift signs and preceding gauge histories in the pinned case. Every smooth transcript with negative sign has a fundamental Wilson action satisfying
$$
 \liminf_{N\to\infty}S_W/N^2\ge16 .                                 \tag{2}
$$
This sharp coefficient uses the project's \(S_W=4\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)\) without the inverse bare coupling. The smooth adjoint constant-flux transcript in [the original negative-flux construction](negative_flux_pfaffian.md) attains equality in the limit.

**Index and doublets.** The torus second integral cohomology surjects onto its cohomology modulo two, since the following integral third cohomology group is torsion free. Choose an integral lift \(c\) of the six fluxes. For completeness a \(U(2)\) lift exists here: take local \(SU(2)\) lifts of the oriented transition functions on a good cover. Their triple products are the signs representing the obstruction class. Change the chosen lifts by signs so these products are \(\exp(i\pi n)\) for an integer cocycle \(n\) representing \(c\). A real smooth cochain with coboundary \(-\pi n\) exists by a partition of unity (the sheaf of smooth real functions is fine). Multiply the lifted transitions by its scalar phases. This gives a rank-two complex vector bundle with determinant first Chern class reducing to the prescribed fluxes. Denote its actual determinant class by \(c_1\) and its second Chern class by \(c_2\).

The complexification of the original real bundle is its traceless endomorphism bundle. For two formal Chern roots \(r_1,r_2\) of the rank-two lift, its three roots are \(r_1-r_2,0,r_2-r_1\). The degree-four Chern character of the adjoint bundle is consequently \((r_1-r_2)^2=c_1^2-4c_2\). The flat spin torus has unit \(\widehat A\) class, including its original thermal spin structure, so the chiral Dirac index is this degree-four class evaluated on the oriented torus, up to the chosen chirality sign. For integers \(n_{ij}\) giving the coefficients of \(c_1\) in the ordered coordinate two-form basis,
$$
 \langle c_1^2,[T^4]\rangle
   =2(n_{01}n_{23}-n_{02}n_{13}+n_{03}n_{12}),\qquad
 n_{ij}\bmod2=w_{ij}.
$$
In particular the index is even and its half modulo two is precisely the exponent of (1).

The differential-geometric index applies to the actual sampled Wilson inertia by [Aoki et al., Definition 3.3 and Theorem 3.8](https://arxiv.org/pdf/2407.17708): use the complexified three-dimensional holonomy, thermal spin structure and fixed dimensionful regulator mass \(M=1\) on the unit physical torus. With the project's normalization, multiplying their Wilson operator by \(1/N\) gives the original dimensionless Wilson operator at bare mass \(-1/N\). The positive scale does not change its half-signature. For sufficiently large integer \(N\) that half-signature equals the continuum index up to sign. The adjoint elementary chords are at most \(C_A/N^2\) by smoothness. The curvature gap at kernel mass minus one and the scalar mass-displacement bound in [the Wilson curvature calculation](wilson_curvature_singular_rank.md) give a nonvanishing gap between \(-1/N\) and \(-b/\log N\). Thus the two masses have the same half-signature at the original thermal seam. Division of its change from the positive-mass half-signature zero by two counts net Kramers doublets. The original positively oriented mass therefore changes sign according to (1). A terminal pin of norm \(O(1/N)\) is smaller than the resulting gap at \(-b/\log N\), so varying its strength from zero to its true value preserves the sign for each history.

**The number of central faces.** Let \(\varepsilon_N=\max_p\|I-\operatorname{Ad}U_p\|\). For large \(N\) each adjoint face holonomy has a unique fundamental lift near identity. The physical fundamental plaquette equals that lift times one definite sign \(z_p\). These signs form a cellular representative of \(w_2\). To verify the identification fix frames at vertices and extend them over the directed edge skeleton. On each edge there are two homotopy classes of such extensions relative to the endpoint frames; relative to parallel transport these correspond to the two chosen fundamental edge lifts. On a face, use a smooth frame on the entire closed square. Contracting its small holonomy along shrinking rectangles picks the unique near-identity lift, since the smooth curvature controls every subrectangle by \(C_A/N^2\). The winding obstruction to extending the chosen edge frames over the face is therefore exactly the sign by which their ordered product differs from this near-identity lift. By the obstruction definition of \(w_2\), these face obstructions give the asserted class. In particular changing lifts at any edges adds their cellular coboundary.

For each axis pair with \(w_{ij}=1\), the product of \(z_p\) over every parallel coordinate two-torus is negative. The \(N^2\) translates obtained by varying the complementary coordinates have disjoint faces, requiring at least \(N^2\) negative faces of that orientation. Different orientations cannot use the same face. If the eigenphases of \(U_p\) are \(\pm\alpha\), then \(\|I-\operatorname{Ad}U_p\|=2|\sin\alpha|\). Thus each negative face costs at least \(4(1+\sqrt{1-\varepsilon_N^2/4})\) in the fundamental Wilson action. Altogether,
$$
 S_W\ge4 N^2(1+\sqrt{1-\varepsilon_N^2/4})
                   \sum_{i<j\;\mathrm{coordinate\ planes}}w_{ij}.    \tag{3}
$$
A negative sign in (1) requires nonzero flux in at least two planes, which proves (2). The [explicit two-plane flux](negative_flux_pfaffian.md) has action \(8N^4[1-\cos(\pi/N^2)]+16N^2\cos(\pi/N^2)\), so its quotient by \(N^2\) tends to 16. Each smooth liftable fundamental transcript has all six fluxes zero and positive oriented Pfaffian; nonliftable adjoint transcripts have the signs prescribed by (1). Inequality (3) gives a deterministic action cost in the specified smooth-transcript class. It does not count rough sign-changing histories or bound their entropy in the physical partition.

**Optimizing the fundamental lifts of a prescribed smooth connection.** Put \(h=\sum_{i<j}w_{ij}\). Within each nonzero plane class there is an explicit elementary cocycle taking value minus one exactly on the \(ij\)-plaquettes whose two base coordinates \(x_i,x_j\) are their last lattice coordinates, independently of the other two coordinates. It is closed since its value is constant in both transverse directions; its only nonzero period is the chosen coordinate period. The product for all active planes therefore has exactly \(hN^2\) negative faces and the same cohomology as the actual face cocycle. Their ratio is a cellular coboundary. Flipping the fundamental edge lifts by its generating one-cochain realizes exactly these prescribed center sheets with no change in adjoint data or Pfaffian.

For each face write \(c_p=|\operatorname{tr}_{\bf2}U_p|/2\) and \(c_*=\sqrt{1-\varepsilon_N^2/4}\). These are unchanged by the chosen lifts. For each lift the exact action is the strictly center-corrected part \(4\sum_p(1-c_p)\) plus \(8\sum_{p:z_p=-1}c_p\). The lower bound from the mandatory face count and the upper bound from the constructed sheets give
$$
 0\le 8hN^2+4\sum_{p\;\mathrm{faces}}(1-c_p)-\min_{\mathrm{edge\ lifts}}S_W
       \le 8hN^2(1-c_*) .
$$
Since \(\varepsilon_N\le C_A/N^2\), the upper bound tends to zero. On a unit physical torus in each smooth local frame the short oriented face has logarithm \(N^{-2}F_{ij}(x)+O_A(N^{-3})\) in the real three-dimensional defining representation, where \(F_{ij}\) is its curvature component. In a local fundamental lift the trace of the curvature square is a quarter of its trace in the three-dimensional representation, and the trace of the linear logarithm vanishes. Taylor expansion and the Riemann sum yield the exact limit
$$
 \lim_{N\to\infty}\left(\min_{\mathrm{edge\ lifts}}S_W-8hN^2\right)
   =-\frac14\int_{T^4}\sum_{i<j\;\mathrm{coordinate\ planes}}
                     \operatorname{tr}_{\bf3}\big(F_{ij}(x)^2\big)\,d^4x .
$$
The formula holds for every fixed smooth adjoint connection, with either Pfaffian sign, and allows different instanton numbers with the same six fluxes.

**All center lifts at nonzero temperature.** Retain the same fixed adjoint links and their plaquette magnitudes \(c_p\). After removing the common Boltzmann factor and lift multiplicity, denote the sum of the remaining Wilson weights in face-sign class \(w\) by \(Z_w(c_p)\). Its summands are \(\exp[-2\beta\sum_{p:z_p=-1}c_p]\) on all closed face-sign representatives of \(w\). The zero-class expression \(Z_0(c_p)\) defines the unfrustrated comparison at exactly the same magnitudes; it need not be the actual untwisted fine partition of these adjoint links. The fixed sheet representative just constructed, added modulo two to every zero-class configuration, gives the lower bound. The connected dual-surface counting argument in [the original thermal area comparison](../signed_window/thermal_center_flux_area.md), with all six classes compared to zero before performing the adjoint integral, gives the upper bound:
$$
 e^{-2\beta hN^2}\le \frac{Z_w(c_p)}{Z_0(c_p)}
   \le 2 e^{-(2\beta c_*-C)hN^2}\quad(h>0).
$$
In detail, remove all homologically nontrivial connected dual-face components. The remaining configuration has zero class. Their total area \(s\) is at least \(hN^2\), and each removed connected component has at least \(N^2\) faces. There are at most \(D^s\) collections: choose their ordered area composition, a root for each component in at most \((6N^4)^{s/N^2}\) ways, then a connected shape at each root by a doubled spanning-tree walk in a bounded degree graph. Their total cost is at most \(e^{-2\beta c_*s}\). Given their labels the map to the zero-class configuration is injective, so summing the geometric tail proves the bound. Consequently for every smooth transcript at diverging stiffness,
$$
 \lim_{N\to\infty}-\frac1{\beta N^2}\log\frac{Z_w(c_p)}{Z_0(c_p)}=2h .
$$
The unconditional temporal-flux bound with the ordinary physical partition uses the eight realizable electric twists as proved in the linked area comparison.
