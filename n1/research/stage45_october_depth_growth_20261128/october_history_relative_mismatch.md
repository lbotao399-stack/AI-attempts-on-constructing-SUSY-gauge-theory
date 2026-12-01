# A depth-uniform discounted bound in exact interlevel gauge coordinates

This auxiliary estimate uses the complete tagged October gauge history at any depth \(k\), the bare fine Wilson gauge action and uniformly positive penalty coefficients after factoring a common \(g^{-2}\). It permits an arbitrary real terminal \(V\). Use the nested centered forests of [the joint history proof][history].

Let \(S_j(U_{j+1})\) be the local staircase lift by one level, copying each coarse link to all its crossing fine links and setting internal links to identity. In the nested forest chart, introduce exact **relative link** coordinates
\[
 A_j(e)=S_j(U_{j+1})_e^{-1}U_{j,e},\qquad
 D_j=\|A_j-I\|_2 .
\]
The forest links stay fixed. In coarse-to-fine order the change from all independent \(U_j\) to all independent \(A_j\) is triangular. Each conditional link map is a compact Haar translation, so it preserves exactly the product of compact Haar measures. \(U_k=V\) remains fixed. This is a change of integration coordinates, with no modification of branch tests, tags or penalties.

For a fixed complete tag assignment put
\[
 s_j=\|F_j-I\|_2,\qquad
 x_j=\|U_{j+1}-Q_j^{\rm g}(U_j;t_j)\|_2 .
\]
There is a uniform one-level constant \(A\ge2\) such that
\[
       D_j\le A(s_j+x_j),\qquad
       s_{j+1}\le A(s_j+x_j).                                  \tag{1}
\]
For the first inequality, an internal nonforest link is the root–link–root loop in the forest and its chord is bounded by its bounded plaquette fill. A crossing link differs from the thin transport \(T_j(U_j)\) by a bounded filled loop from the two roots. Both bounds are in the original fixed forest frames. Finally the thin transporter differs from \(U_{j+1}\) by at most the actual prediction defect plus the predictor-versus-thin bound in the [one-level proof][identity], which applies to all original tags. Sum the local comparisons with their fixed incidence. For the second inequality, compare the coarse plaquette to the thin plaquette by telescoping its four links, then fill the thin \(3\) by \(3\) rectangle by fine plaquettes. The same fixed incidences apply. All statements use the cover for path fillings before periodic projection, and require no small-field assumption.

Choose \(\omega>0\) with \(A\sqrt\omega\le1/2\), and set \(y_j=\omega^{j/2}s_j\), \(z_j=\omega^{j/2}x_j\). From (1), \(y_{j+1}\le A\sqrt\omega(y_j+z_j)\). Let \(\rho=A\sqrt\omega\). Iterating gives \(y_j\le\rho^j s_0+\sum_{i<j}\rho^{j-i}z_i\). The \(\ell^1\) summability of the geometric kernel and the \(\ell^2\) triangle inequality yield
\[
 \left(\sum_{j<k}\omega^js_j^2\right)^{1/2}
       \le C\left(s_0+\left(\sum_{j<k}\omega^j x_j^2\right)^{1/2}\right).
\]
Use (1) once more to obtain
\[
 \sum_{j<k}\omega^j D_j^2\le C\left(s_0^2+\sum_{j<k}x_j^2\right). \tag{2}
\]
The cost \(G_{\rm tag}\) is the positive weighted sum of the squared fine plaquette defects and exact pin defects. Therefore
\[
                         G_{\rm tag}\ge c\sum_{j<k}\omega^jD_j^2
\]
with \(c,\omega\) independent of \(k\), volume and terminal holonomy. Averaging the exact bond tags at any fixed site tags preserves the resulting upper bound on the gauge density, since their product probability has mass one. Zero site weights are allowed as before.

The estimate controls one-step staircase mismatches in the exact triangular Haar coordinates. It is an absolute energy lower bound, so it does not give the relative coercivity around a curved stationary field after subtracting its energy. The weights decay in the depth; neither a physical scale-invariant interaction norm nor a step-invariant output class follows.

[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189
[identity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/october_identity_covariance.md

## Scalar level weights cannot condition the staircase mismatch Hessian

Take identity terminal links and consider the Hessian at the identity of the exact relative link chart above. Hold all \(A_j=I\) for \(j<k-1\). The induced lower fields are the coherent staircase of \(U_{k-1}=A_{k-1}\). These variations lie entirely in the same level of the relative-coordinate tangent space.

One tangent is a flat toron: let \(U_{k-1}\) be the side-three staircase of an artificial flat terminal field whose links in one direction are \(\exp(it\sigma_a/2)\). Keep the actual terminal argument equal to identity. All earlier costs vanish and the last penalty is \(c_{k-1}V_k(1-\cos(t/2))\). Its relative-coordinate tangent has squared norm \(27V_k\), because each varied artificial terminal edge has \(3^3\) crossing copies on level \(k-1\). Its Rayleigh quotient is bounded above by a uniform constant.

For a second tangent, vary just one nonforest link of \(U_{k-1}\) by \(\exp(it\sigma_a/2)\). On its own scale at least one plaquette has first-order angle of modulus one. If a coarse field \(U\) is lifted by a staircase of side \(m=3^{k-1}\), each of its plaquette prices occurs exactly \(m^2\) times on the fine lattice. A fine plaquette crosses both of the two relevant cell facets only at the unique boundary coordinate in each of its oriented directions, and its two transverse coordinates are free. Those words give the corresponding coarse plaquette. The other fine plaquettes have trivial words, since opposite single crossing links cancel. The equality
\[
                     S_W(E_0(U))=m^2 S_W(U)
\]
therefore holds exactly for compact fields. The fine Wilson contribution to the second directional derivative is at least \(c m^2\), and all other squared costs have nonnegative Hessian at the identity. The relative tangent norm of that one link is one.

Any positive scalar weights on the respective level norms multiply the denominators for these two top-level Rayleigh tests by the same factor. Consequently the condition number of the full relative-coordinate Hessian in any such weighted norm is at least \(c\,3^{2(k-1)}\). The conclusion also applies to the geometric discount in (2). A scalar rescaling of those relative coordinates alone cannot give both uniform coercivity and a uniform upper Hessian bound.

## A curvature-controlled distributed lift at the linearized level

There is a direct curvature-preserving replacement for the staircase *in the linearized smooth chart*. Its distinction from the nonlinear actual predictor is important.

Write a fine site as \(mx+r\) with \(r_\nu\in\{0,\ldots,m-1\}\), and let \(b_0(t)=1-t,\ b_1(t)=t\). For a coarse Lie-algebra edge field \(a\), define the fine edge in direction \(\mu\) by
\[
 (\mathcal I_m^1 a)_\mu(mx+r)=m^{-1}
  \sum_{\epsilon\in\{0,1\}^{\{\nu:\nu\ne\mu\}}}
      \prod_{\nu\ne\mu} b_{\epsilon_\nu}(r_\nu/m)\,
                      a_\mu(x+\epsilon).
                                                                  \tag{3}
\]
Here \(\epsilon_\mu=0\) in the coarse index. Use full multilinear interpolation for coarse zero-forms, and the analogous prefactor \(m^{-2}\) with interpolated transverse coordinates for two-forms \(\mathcal I_m^2\). Taking a forward difference in one transverse direction differentiates its linear weight and gives its coarse forward difference times \(m^{-1}\). At an end of the cell the weights at \(1\) agree with the next cell's weights at \(0\). Hence on the integer cover, including across cells,
\[
 d\,\mathcal I_m^0=\mathcal I_m^1d,\qquad
 d\,\mathcal I_m^1=\mathcal I_m^2d,\qquad
                 T_{\rm lin}\mathcal I_m^1=I .
\]
The last identity sums the \(m\) directed links on the thin path from \(mx\) to \(m(x+e_\mu)\), where all transverse weights select the base coarse edge. Periodic identification preserves these identities. Jensen's inequality in the transverse weights, followed by translation of each coarse summation, gives in four dimensions
\[
 \|d\,\mathcal I_m^1 a\|_2^2
   \le m^{4-4}\|da\|_2^2=\|da\|_2^2.
\]
The interpolation also descends through successive root-fixed forest gauges. Apply it on the next finer level, then regauge its intra-cell forest by linear site angles vanishing at the retained roots. Thin transports and linear curvature are unchanged by that regauging, and the identity \(d\mathcal I_m^0=\mathcal I_m^1d\) preserves the gauge covariance of the extension.

## Square-summability of the actual linearized predictor errors

The smooth October predictor on a positively oriented coarse edge \(e\) is equivariant under reflections in every coordinate transverse to \(e\). This uses the actual definitions in [Patch.lean][patch] and [Block.lean][block]. A transverse reflection fixes the two retained roots and leaves the oriented connector line in direction \(\mu(e)\) unchanged up to reflecting its base point. It permutes the centered patch sites and the rolls of the centered convolution. A coordinate-ordered path reflects to the coordinate-ordered route in the same axis order with the reflected endpoint directions. Thus it permutes the scores of the complete all-order path average. By uniqueness of the anchored minimizing branch and uniqueness of the best connector average near identity, the reflection transports both minimizing choices and leaves the edge prediction covariant. The thin transporter has the same equivariance. The statement concerns the actual common smooth branch, which is the branch used in the Hessian.

Let \(R=Q_{\rm lin}^{\rm g}-T_{\rm lin}\) be the resulting finite local linear difference, for an edge in a fixed cover patch. The gauge covariance of both maps makes \(R\) vanish on every fine gradient. Fix a rooted tree in that patch and add a fine gradient to kill its tree angles. Each remaining link is then its root–link–root cycle, a fixed bounded plaquette fill. Consequently \(R_e\) is a finite linear combination of fine plaquette curls \(F_{\rho\sigma}(y)\) at finitely many positions \(y\), with bounds independent of volume and level.

For any orientation \(\rho,\sigma\), take an affine fine link field on the cover whose only nonzero constant curl is \(F_{\rho\sigma}\). Choose a reflection transverse to \(e\) along one of those two axes. It negates that curl and creates no other curl. Fields with the same curls in the local box differ by a gradient, so the reflected field has \(R_e\) equal to minus the original \(R_e\). Reflection covariance also fixes \(R_e\), since it fixes the oriented output edge. The value is zero. This proves that the positional coefficients of \(R_e\) sum to zero for each curl orientation. Subtract one reference plaquette of each orientation and telescope the bounded differences between its curl and those at the other positions. Bounded incidences over all coarse edges give
\[
        \|(Q_{\rm lin}^{\rm g}-T_{\rm lin})u\|_2
                   \le C\|\nabla d u\|_2 .                       \tag{4}
\]
All constant-curvature comparisons take place on lifted finite boxes, so they do not require a periodic affine link field. All differences in (4) are periodic after projection.

The tensor maps \(\mathcal I_m^p\) compose exactly under integer subdivision. In a transverse axis they are evaluations of the same piecewise-linear function, even when a fine interval meets a coarse endpoint. In an oriented axis they are piecewise-constant coefficients with one factor of inverse subdivision length per oriented axis. Products of these one-dimensional rules give \(\mathcal I_m^p\mathcal I_\ell^p=\mathcal I_{m\ell}^p\) with the intermediate lattice understood. For \(F_m=\mathcal I_m^2F\), a forward difference in a transverse axis supplies \(m^{-1}\) at every fine site, so
\(\|\Delta_\nu F_m\|_2^2\le m^{-2}\|\Delta_\nu F\|_2^2\) on that component. In either oriented axis the difference is nonzero only across the single last fine value of that coordinate in each coarse cell. Its magnitude has the same \(m^{-2}\) scaling as \(F_m\), and only \(m^3\) sites per coarse cell contribute. Hence
\(\|\Delta_\nu F_m\|_2^2\le m^{-1}\|\Delta_\nu F\|_2^2\) in that case. Both estimates follow by Jensen in the remaining transverse weights. Summing gives
\[
                         \|\nabla F_m\|_2^2\le C m^{-1}\|F\|_2^2 .
                                                                  \tag{5}
\]

At flat identity fix an arbitrary top nonforest angle \(a\) at level \(k-1\). Build a lower quadratic test history by successive tensor interpolation, with each fine intra-cell forest reset by a linear gauge change fixing its retained roots. Its plaquette curls are exactly \(\mathcal I_m^2 da\) at level \(j\), \(m=3^{k-1-j}\), by the commuting identities and the gauge invariance of linear curl. Its thin transports are exactly the next fields. Equations (4)–(5) show that the sum of the **actual** earlier predictor mismatch squares is at most
\[
 C\|da\|_2^2 \sum_{j<k-1}3^{-(k-1-j)}
                  \le C'\|da\|_2^2.
\]
The fine Wilson curvature term has the same bound by the contraction in (3). The last pin to the prescribed identity costs at most \(C\|a\|_2^2\) by the fixed one-level predictor row bound. Thus for this test history the full actual gauge quadratic cost is at most \(C(\|da\|_2^2+\|a\|_2^2)\) with \(C\) independent of depth. This gives an upper extension estimate, not a uniform Hessian or complement lower bound in that lift's coordinates.

## A route for the nonlinear lift

A local compact extension of the tensor map can be sought in the same root frames. At linear order, the identity \(d\mathcal I_m^0=\mathcal I_m^1d\) allows a fine gradient subtraction so that the interpolant of a coarse pure gradient becomes the staircase of that gradient. Specifically, at \(mx+r\) subtract the gradient of the multilinearly weighted ordered coarse paths from \(x\) to the \(2^4\) surrounding vertices. Its response to \(d\alpha\) is the difference of the multilinear scalar \(\mathcal I_m^0\alpha\) and the scalar \(\alpha(x)\) on the staircase cell. The difference between the resulting edge lift and the staircase therefore kills coarse gradients. On its bounded coarse stencil it can be written by tree fillings as a fixed linear combination of coarse plaquette curls. Along every retained straight path this correction is zero, since interpolation and the subtracted gradient agree with the staircase on that line.

The coefficients of this local correction give a constructive nonlinear candidate: use logarithms of coarse plaquette words transported back to the fine link's source cell frame, and exponentiate their linear combination on the left of the staircase link. It is gauge covariant in the extended coarse frames, preserves exact thin transport by assigning zero correction on those lines, and has the distributed derivative above at identity. For a single ratio-three step, local flattening and the small-angle Taylor estimates suggest controlling its fine curvature by the covariantly transported tensor two-form plus a quadratic local-curvature error. What still needs a proof is a nonlinear, volume- and depth-compatible analogue of (4)–(5) for this candidate and the actual smooth predictor, paying the cumulative covariant derivative errors as well as the nonlinear energy defects. The complete rough branch requires a complementary simultaneous relative-coercivity estimate. Neither the linear test history nor the local candidate supplies the physical Majorana source scaling or a step-invariant output norm.

[patch]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Patch.lean
[block]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/Block.lean
