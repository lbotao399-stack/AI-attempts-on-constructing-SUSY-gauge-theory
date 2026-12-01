# A depth-uniform nonlinear distributed gauge trial history

Use the original ratio-three October gauge kernel with positive bounded gauge coefficients after taking out \(g^{-2}\). Work in fundamental \(SU(2)\) and use its bi-invariant norm on Lie-algebra logarithms. At every level retain all original tag choices. This note constructs a local compact lift of a sufficiently small-intrinsic-curvature terminal field, with arbitrary terminal holonomy, whose full actual gauge history cost is bounded above independently of depth. It uses the tensor interpolation and the actual predictor reflection calculation in [the relative mismatch note](october_history_relative_mismatch.md).

Let \(F(U)_p=\log U_p\) on the small real principal neighborhood of the identity. Write \(\delta=\|F(U)\|_\infty\). Let \(\nabla_U F\) be the collection of forward differences of each plaquette plane, transporting the next plaquette to the old base using the common oriented link. All \(2\)-norms sum the actual positive link or plaquette labels on their own lattice. Constants below refer to the fixed one-step ratio \(m=3\) and are independent of the volume or the number of repeated steps.

## Exact compact local construction

For the linear Lie-algebra edge field \(a\), use the tensor maps \(\mathcal I_m^p\) of the mismatch note. Use the uncentered assignment \(z=mx+r\), \(0\le r_\nu<m\), for the initial formulas. The centered forest is imposed afterwards and fixes the same retained roots \(mx\). At a fine site \(z\), define \(\chi_a(z)\) to be the multilinear interpolation weights on the \(2^4\) coarse corners of its coarse box, each multiplying the directed sum of \(a\) on a fixed coordinate-ordered path from \(x\) to that corner. If \(a=d\alpha\), this gives \(\chi_a(z)=\mathcal I_m^0\alpha(z)-\alpha(x)\). Thus
\[
     L_m a=\mathcal I_m^1 a-d\chi_a
\]
takes coarse gradients to the staircase of those gradients. It has curl \(dL_m a=\mathcal I_m^2 da\). Its difference from the linear staircase edge \(E_{\rm lin}(a)_e\) annihilates all coarse gradients on a fixed local cover box. Choose a fixed rooted tree and corresponding plaquette fillings in that box. As a result there are fixed real coefficients, for each fine edge type \(e\) inside one \(m\)-cell, giving
\[
            (L_m a-E_{\rm lin}(a))_e
                      =\sum_p c_{e,p}(da)_p .
\]
This follows by subtracting the gradient determined by the coarse tree: every remaining link is the linear sum of the plaquettes of its root–link cycle fill. All stencils, coefficients and incidence counts are bounded because \(m=3\) is fixed. Along each retained straight path the difference is identically zero: \(\chi_a\) is the linear fraction of its corresponding coarse edge angle on the path, and the subtraction moves the entire coarse angle to the staircase crossing. For those fine links take every coefficient \(c_{e,p}=0\).

For any actual coarse \(U\) with \(\delta\) small, fix once and for all a bounded coarse path from the source anchor \(x\) of each fine edge to every required coarse plaquette base \(p_0\). If its transport is \(P_{x,p_0}(U)\), define the actual fine link
\[
 (\mathcal J U)_e=
  \exp\left(\sum_p c_{e,p}
       \operatorname{Ad}(P_{x,p_0}(U))F(U)_p\right) E(U)_e ,
                                                                  \tag{1}
\]
where \(E(U)\) is the exact staircase in the indicated cell assignment. Each summand in parentheses is a Lie element based at \(x\). Therefore the link is gauge covariant for the coarse site gauge extended constantly to the fine anchor cells. It is an exact \(SU(2)\) link, is local, and preserves the prescribed thin coarse transports exactly by the choice of zero coefficients along their paths. Its derivative in a small Lie-algebra link chart at identity is \(L_m\). Regauge each newly constructed finer level along its centered intra-cell forest before constructing the next one. The site transformations are identity at the retained roots, so they leave all previously constructed coarser fields and penalties unchanged. The current thin transport and exact gauge prediction share their two fixed retained endpoint frames, so their costs are unchanged as well. Gauge-invariant curvature norms are preserved.

## Intrinsic Taylor comparison

Put \(U'=\mathcal J U\) and \(F'=F(U')\). For a chosen fine face or nearest-neighbor comparison, take an enlarged fixed coarse cover box containing every coarse link, plaquette, path and source in its formula. Tree flatten this box. Its gauge-fixed coarse links have angles bounded by \(C\ell\), where \(\ell=\sum_{p\ {\rm in\ the\ box}}\|F(U)_p\|\). Indeed each link becomes a bounded filled root cycle, and products of local plaquettes are controlled by the sum of their Lie norms. The frame is extended constantly into the fine anchor cells for this comparison. This procedure is applied on the cover and also when the terminal field has nontrivial holonomy. Products and charts outside the bounded comparison box are irrelevant.

In this local gauge let \(a\) be the coarse link angles. The formula (1) is analytic in the small local arrays. All transport adjoints are identity up to \(O(\ell)\). Taylor expansion of the local exponential and products, with the fixed finite stencil, gives
\[
 F'=d L_m a+O(\ell^2)=\mathcal I_m^2 da+O(\ell^2).
\]
Also \(F(U)=da+O(\ell^2)\) on the coarse box. Thus \(F'\) differs from the covariantly transported tensor \(\mathcal I_m^2 F(U)\) by \(O(\ell^2)\). To define that tensor at a fine anchor \(x\), use the same positive multilinear weights and factor \(m^{-2}\), transporting each coarse \(F(U)\) from its base back to \(x\) by a fixed path in the box. The difference from the ordinary tensor in this chosen local gauge is \(O(\ell^2)\) as well. In arbitrary frames both quantities transform by the same adjoint, so the error estimate is intrinsic.

For each positive plane \(\rho,\sigma\), compare its neighboring fine faces in direction \(\nu\) by the actual \(U'\) link. In the same flattened enlarged stencil, the transport correction to the ordinary difference is \(O(\ell^2)\), since the fine link is identity up to \(O(\ell)\) by (1). The exact linear tensor difference formula is:
- if \(\nu\) is transverse to \(\rho,\sigma\), it is the interpolation of the coarse difference \(\Delta_\nu (da)_{\rho\sigma}\) in the remaining transverse directions, with factor \(m^{-3}\);
- if \(\nu\) lies in that plane, it is zero except at the last fine coordinate in the \(\nu\) direction, where it is the transverse interpolation of that same coarse difference with factor \(m^{-2}\).

The ordinary coarse difference of \(da\) can be replaced by the covariant \(\nabla_U F(U)\) at error \(O(\ell^2)\). Its covariant tensor is defined, again, by transporting every coarse input back to the same fine anchor on fixed bounded paths. Thus the fine covariant derivative is that tensor plus an intrinsic \(O(\ell^2)\) local error.

The stencil counts give \(\|\ell^2\|_{2,\mathrm{fine}}\le C\delta\|F(U)\|_{2,\mathrm{coarse}}\) on each of these face and difference families, because \(\sup\ell\le C\delta\) and \(\sum\ell^2\le C\|F(U)\|_2^2\) by bounded incidence. Their pointwise errors are \(O(\delta^2)\). All input transport maps are isometries. Consequently Jensen's inequality and the linear counts give the full estimates
\[
 \begin{aligned}
 \|F'\|_\infty&\le (m^{-2}+C\delta)\delta,\\
 \|F'\|_2&\le (1+C\delta)\|F(U)\|_2,\\
 \|\nabla_{U'}F'\|_2&\le m^{-1/2}\|\nabla_U F(U)\|_2
                                      +C\delta\|F(U)\|_2 .
 \end{aligned}                                                     \tag{2}
\]
For the third bound the squared norm factors are \(m^{-2}\) on transverse components, and \(m^{-1}\) on in-plane components because only \(m^3\) of the \(m^4\) fine positions in a cell contribute. Summing all orientations gives the stated weaker common \(m^{-1/2}\) norm factor. No semigroup assertion about the nonlinear compact maps is made or needed.

## Actual predictor along the constructed history

For any fine \(U\) of small intrinsic curvature and the actual October smooth predictor \(Q^{\rm g}(U)\), express its difference from the thin transporter as the Lie element
\(\log[Q^{\rm g}(U)_eT(U)_e^{-1}]\) at the source retained root. Small intrinsic curvature on the bounded stencils forces the minimizing-frame and best-prediction conditions by tree flattening and the original word-fill estimates. These branch conditions depend on the field and connector, independently of their finite tag labels. The original site and bond weights are then uniform and all actual tag values have the same smooth prediction. In local gauge the difference is analytic and its derivative \(R_e\) at identity has the curl form in [the mismatch note](october_history_relative_mismatch.md), with positional coefficients summing to zero separately for each plane. Its Taylor remainder is \(O(\ell^2)\) by the same local flattening. For each plane one can subtract a reference face and replace ordinary curl differences by covariant nearest-neighbor differences transported to the retained root, introducing only \(O(\ell^2)\). This follows in the comparison gauge where all paths are identity up to \(O(\ell)\), and then by covariance in arbitrary frames. Thus
\[
       \|\log(Q^{\rm g}(U)T(U)^{-1})\|_2
            \le C\left(\|\nabla_U F(U)\|_2+\delta\|F(U)\|_2\right).
                                                                    \tag{3}
\]
There is no linear-in-curvature term lacking a derivative: its absence is the actual transverse reflection statement in the smooth branch, using the centered rolls and the complete all-order path score. The logarithm in (3) exists on the admitted small-curvature rectangle by the original predictor-versus-thin comparison.

Now take \(U_k=V\) admissible with sufficiently small fixed curvature \(\delta_k\), and choose the real compact test history recursively \(U_j=\mathcal J(U_{j+1})\) for \(j=k-1,\dots,0\), regauging each centered forest. The thin transport at every step is its actual \(U_{j+1}\). By (2) the curvature sup norm decays geometrically descending the scales, while \(\|F(U_j)\|_2\le C\|F(V)\|_2\) since \(\prod (1+C\delta_j)\) is bounded. Write \(D_j=\|\nabla_{U_j}F(U_j)\|_2\). The recurrence \(D_j\le m^{-1/2}D_{j+1}+C\delta_{j+1}\|F(V)\|_2\) and \(D_k\le C\|F(V)\|_2\) give
\(\sum_{j=0}^k D_j^2\le C\|F(V)\|_2^2\) by the geometric convolution in \(\ell^2\). The original positive Wilson gauge cost is bounded by the fine squared curvature, and the original predictor costs by (3) and the decay of \(\delta_j\). Therefore the full exact compact history at this trial satisfies, for every tag,
\[
                       G_{\rm tag}(U_0,\ldots,U_{k-1};V)
                                   \le C\|F(V)\|_2^2 .             \tag{4}
\]
The constants and the small intrinsic curvature domain in (4) do not shrink with depth. The construction has its original holonomies and no deletion of a physical field, though (4) evaluates a particular trial history. It gives a depth-uniform upper bound on the classical stationary candidate energy. It does not bound the complete relative energy around a stationary point, the Gaussian precision in the corresponding distributed fluctuation coordinates, or the physical source and output interaction norms required for iteration.


## A matching depth-uniform lower bound for the actual quadratic classical energy

The exact nonlinear upper bound in (4) has a matching quadratic lower bound at identity. This part uses the actual linearized gauge predictor rather than the tensor lift as a substitute.

At a coarse oriented link \((x,\mu)\), differentiate the actual optimal connector average. Since its reference quaternion is identity and its weighted first-order increments are tangent, its derivative is their weighted average. Let \(h_x(z)\) be the derivative of the anchored minimizing frame in the patch at \(x\). The predictor derivative has the exact form
\[
 \begin{aligned}
  (Q_{\rm lin}^{\rm g}a)_\mu(x)
     &=(\bar T a)_\mu(x)-(\Delta_\mu\bar h)(x),\\
  (\bar T a)_\mu(x)
     &=\sum_z w(z)\sum_{\ell=0}^{m-1}a_\mu(mx+z+\ell e_\mu),
    \qquad
  \bar h(x)=\sum_z w(z)h_x(z) .
 \end{aligned}
\]
Indeed the connector is the left anchored frame, the straight line from offset \(z\), and the inverse right anchored frame at that same offset. The weighted frame difference is exactly the displayed coarse gradient. Thus on the gauge quotient \(Q_{\rm lin}^{\rm g}\) acts by the averaged thin operator \(\bar T\). The same centered \(J\)-fold convolution weights in the original kernel have uniform residues modulo \(m\): one normalized uniform centered \(m\)-box has one point per residue, and convolution preserves uniformity. In particular \(\sum_{z\equiv u\ {\rm mod}\ m}w(z)=m^{-4}\).

Cauchy–Schwarz in the straight line and Jensen in \(z\) give
\[
 \|\bar T a\|_2^2\le
 m\sum_{x,z,\ell}w(z)\lvert a_\mu(mx+z+\ell e_\mu)\rvert^2
                 =m^{-2}\|a\|_2^2
\]
with the sum over \(\mu\) understood. For each fixed \(\ell\), the sum over \(x,z\) gives \(m^{-4}\) times the full fine sum by uniform residues. The discrete curl of \(\bar T a\) is the average of the \(m\) by \(m\) rectangular sums of fine curl in the corresponding plane. The identical argument with \(m^2\) terms gives
\(\|d\bar T a\|_2^2\le\|da\|_2^2\), the critical four-dimensional factor \(m^4m^{-4}\). The operator \(\bar T\) sends exact gradients to gradients by telescoping the line sum. Therefore
\[
 \|[Q_{\rm lin}^{\rm g}a]\|_2\le m^{-1}\|[a]\|_2,\qquad
           \|dQ_{\rm lin}^{\rm g}a\|_2\le\|da\|_2 ,
 \qquad
 \|[a]\|_2=\inf_\phi\|a-d\phi\|_2 .
\]
These hold also in the centered forest chart since the quotient is unchanged by rooted regauging.

For any linear history \(a_0,\ldots,a_k\) with its actual mismatch \(x_j=a_{j+1}-Q_{j,\rm lin}^{\rm g}a_j\), iterate on the gauge quotient:
the contribution of \(a_0\) to the terminal curl is bounded by \(\|da_0\|_2\), and that of \(x_j\) is bounded by \(C m^{-(k-1-j)}\|x_j\|_2\). Here \(d\) has a fixed bounded norm on the quotient, by bounded nearest-neighbor incidence. The geometric \(\ell^2\) sum gives
\[
 \|da_k\|_2\le C
       \left(\|da_0\|_2^2+\sum_{j<k}\|x_j\|_2^2\right)^{1/2}.
\]
This is the desired lower bound for the full actual gauge quadratic form at the fixed terminal angle \(a_k\). Its upper bound follows from the constructed distributed trial, or directly from the linear tensor and (4)–(5) of the mismatch note starting at the terminal angle and ending at the fine scale. Thus the **minimized actual quadratic classical energy** is comparable to \(\|da_k\|_2^2\) with both constants independent of depth and volume, and its value is zero on flat terminal modes. This quotient comparison does not bound the stationary Hessian of the retained internal variables, and the proof of the lower bound here is quadratic only.
