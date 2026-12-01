# Fixed-depth scalar mass root at small intrinsic terminal curvature

Keep the original tagged October and W5 history at fixed depth \(k\) as in [the fixed-depth composition][history], its weak-coupling correction as in [PR 193][correction], and its flat positive coefficient \(\alpha_k\) as in [PR 194][flat]. The thermal fermion seam is retained. Let \(V\) be any real retained gauge field, \(\delta=\sup_p d(V_p,I)\), and \(x\) a retained site. No assumption restricts the terminal holonomies.

For the exact retained quadratic matrix \(\mathscr D_k\) at zero original sources, define
\[
 F_x(V,m,g)=\tfrac1{12}\operatorname{Re}\operatorname{tr}
       \sum_y\mathscr D_k(x,y)\mathcal T_V(y,x).
\]
Here \(\mathcal T_V(y,x)\) transports from \(x\) to \(y\) in adjoint color along a fixed shortest coordinate path, and includes the original spin seam sign along the same path. It transforms in the two endpoint frames, so the trace is gauge invariant. Use the same path conventions as in the flat result. The estimates are uniform in \(x\).

Let \(f_k(m)=m/(1+m\sum_{j<k}a_j^{-1})\). There is a fixed real mass interval, and on that interval and for small \(\delta,g\),
\[
 F_x(V,m,g)
   = f_k(m)+g^2\gamma_k(m)
       +O_k(\delta^2+g^2\delta+g^3+e^{-c_kN}),                  \tag{1}
\]
where \(\gamma_k(m)\) is the infinite-volume, flat periodic auxiliary coefficient and \(\gamma_k(0)=\alpha_k>0\). For each fixed number of mass derivatives the same estimate holds, with a constant allowed to depend on the derivative order. All angle hypotheses and constants refer to fixed depth.

## Complete stationary and first-correction symbols

Write \(U_*=E(V)\exp(iv)\) in the nested forest gauge. The real gauge-only stationary center satisfies \(\|v\|_\infty\le C_k\delta\). The independent angle variables \(u\) descend from the nonforest links at all levels. Put \(H(V,u)=G_{\rm sm}''(V,u)\), \(K=H(V,v)^{-1}\), \(M_*=M(U_*,m)\), \(P(U)=\operatorname{Pf}(CM(U))/\operatorname{Pf}(C)\), and \(R=M_*^{-1}\). For differentiating about \(v\) use the gapped smooth history neighborhood; no division by \(P\) or inversion of \(M\) at a compact rough history is required.

Let \(D(U)\) be the stationary Schur formula as a smooth function of \(u\) near \(v\), including the exact last pin source map. By the order-\(g^2\) coefficient in [PR 193][correction], the exact quadratic output is
\[
 \mathscr D_k=D(U_*)+g^2 D_2(V,m)+O_k(g^3)
\]
in the connected rooted norm. The coefficient can be written
\[
 D_2=\sum_i \mu_i\,\partial_iD
      +\tfrac12\sum_{i,j}K_{ij}\partial_i\partial_jD
      +\sum_{i,j}K_{ij}\ell_i\,\partial_jD,\qquad
 \ell_i=\tfrac12\operatorname{Tr}(R\,\partial_iM).               \tag{2}
\]
All entries here are at \(u=v\). To see the scalar cancellation, take the coefficients at second order in the smooth chart of \(P(U)e^{-\chi^TC D(U)\chi/2}\). Its body is the series of \(P(U)\). The second-order body term multiplying \(D(U_*)\) cancels after division. The cross term of the first scalar and quadratic variations is \(K_{ij}\ell_i\partial_jD\). A square of two purely quadratic source variations has degree four and does not contribute to (2). This is a calculation of the order-\(g^2\) coefficient; the compact remainder is the actual polynomial estimate of [PR 193][correction]. The deterministic mean coefficient is
\[
 \mu_i=\sum_l K_{il}\left[\partial_l\log J(v)
                -\tfrac12\sum_{p,q}G'''_{lpq}(V,v)K_{pq}\right].
\]
This introduces only finitely many further \(K\) factors and local tensors into the expressions in (2). In every trace \(\ell_i\), the factor \(\partial_iM\) ties its endpoints to the fixed support near \(i\). The projection of the connected \(O(g^3)\) remainder is \(O(g^3)\): each degree-two coefficient in the row has an endpoint at the root \(x\), and the transporter matrix is unitary.

## Local comparison of the inverse-series atoms

Use the finite-range powers for \(R=M_*^{-1}\) and \(K=H(V,v)^{-1}\). The corresponding contraction matrices have norm at most \(q_k<1\), uniformly for actual real admitted \(V\) and for mass in a common small complex disk about every real \(m\) in the interval. Also \(\partial_i R=-R(\partial_i M)R\), and differentiating this formula once more gives a sum of products with three \(R\) factors or a local second derivative of \(M\). Thus (2) uses a fixed finite number of inverse factors and fixed-range vertices. The coefficient \(D(U_*)\) uses only the one internal inverse. Expanding the inverses and multiplying by the closing terminal transport gives anchored atoms indexed by their finite-range power degrees. If their total is \(n\), all operator rows, coefficient vertices and transport paths lie within a terminal box of radius \(C_k(1+n)\) about \(x\), since the inverse endpoints are at most their respective ranges apart and each shortest transport has length at most the total path radius. For a fixed \(n\) the number of ways to choose the degrees and the positions of the finitely many vertices and endpoints is polynomial in \(1+n\), with fixed exponent. The norm of each indexed atom is bounded by a fixed polynomial times \(q_k^n\). These bounds do not enumerate every individual microscopic path inside a matrix power; the operator norm controls the whole power.

Consider only atoms with
\[
              1+n\le c_k\min(N/L,\delta^{-1/2}),
                    \qquad L=3^k ,
\]
where the zero-curvature restriction is omitted if \(\delta=0\). Lift the enlarged box to a contractible box. Choose a terminal frame by coordinate-ordered rooted paths and extend each terminal frame constantly into all its nested cells. The plaquette word sweep in the box uses at most \(C_k(1+n)^2\) plaquettes for any link in its rooted tree gauge. Indeed, insert a link between its two coordinate-ordered root paths and commute it past the other coordinate steps, filling the resulting rectangular strips. The distance of each transformed link to \(I\) is bounded by the sum of these plaquette distances, unchanged by the intervening conjugations. Consequently the transformed terminal links have principal angles bounded by \(C_k(1+n)^2\delta\). The remaining nonforest angles \(v\) transform by orthogonal endpoint adjoints in the staircase chart, so their uniform norm remains \(O_k(\delta)\). One may extend the chosen terminal site frames arbitrarily outside the box; trace covariance makes the atom unchanged. Smooth stationarity is equivariant under this frame change because the chart changes by a product of orthogonal adjoint rotations and the small stationary solution is unique. Only the resulting bound on its angle values is used, not a derivative of \(v\) in \(V\).

Freeze these local transformed arrays and interpolate their independent Pauli angles to zero. Data outside the required box may be set to identity and zero in this interpolation because the atom cannot depend on them. The analytically smooth gauge branch and all its fixed-range vertices then remain in a common small-sup chart around the full flat identity. In that chart the gauge Hessian, even at intermediate nonstationary \(u\), has the same positive spectral interval up to a fixed smaller margin, by the finite-range bound on its local derivatives. The internal matrix similarly retains the common accretivity gap. Hence their inverse-series contractions remain bounded by a fixed \(q'_k<1\) along the interpolation. Its derivative on each local vertex costs at most \(C_k(1+n)^2\delta\); the first or second derivative on an operator power is bounded by the product rule and its remaining contraction factors. A derivative on the retained transport costs at most its length times the same angle bound, and a second derivative costs at most its squared length times the squared angle bound. The resulting estimates on the first and second interpolation derivatives of any atom have the form
\[
 C_k(1+n)^{A_k}(q'_k)^n
                  \big[(1+n)^2\delta\big]^r,\qquad r=1,2 .
\]
All statements hold for complex \(m\) in a common smaller mass disk. The transporter is unitary along the real gauge interpolation; no adjoint is differentiated in complex mass.

For each traced stationary atom, regard the terminal and nonforest angle arrays as independent variables. Under simultaneous common color conjugation the open endpoint matrices transform covariantly and the included transport closes the trace. Its first differential at the zero arrays is a sum of invariant linear functionals on the adjoint \(\mathfrak{su}(2)\), and each vanishes. Thus its difference from the flat atom is bounded by the second-derivative estimate. For the isolated coefficient (2), the first-derivative estimate suffices; no cancellation there is needed. The sum of all long-power tails is at most
\[
 C_k\bigl(e^{-c_kN}+e^{-c_k/\sqrt\delta}\bigr).
\]
Here \(k\) is fixed, and \(e^{-c_k/\sqrt\delta}\) is bounded by \(C_k\delta^2\) throughout the small curvature interval. Move the spin seam to a plane at distance \(N/2-O_k(1)\) from the anchor, with its signs carried by \(\mathcal T_V\). The short atoms then agree with their periodic auxiliary comparison at identity. Those seeing the seam or a periodic wrap belong to the exponential length tail. This comparison uses the chosen spin-transported row and does not replace it by a fixed-seam row sum.

Summing the short stationary comparisons gives \(O_k(\delta^2)\); summing the short coefficient comparisons gives \(O_k(\delta)\). On the infinite flat periodic reference these two projections are \(f_k(m)\) and \(\gamma_k(m)\). The well-defined flat infinite coefficient and \(\gamma_k(0)=\alpha_k\) follow from [PR 194][flat]. This proves (1) together with the \(O(g^3)\) absolute contribution from [PR 193][correction]. All analytic comparisons apply to the trace before taking its real part, so Cauchy on the common smaller mass disks gives the claimed real mass derivative estimates.

## Root and range of the sign

Shrink the signed interval if needed so \(f'_k\) is bounded below by a fixed positive number. Equation (1) and its first mass derivative give opposite endpoint signs and a positive derivative for small \(\delta,g\) and large \(N\). Every anchored projection, or any convex average of them, has a unique simple root in that interval. Expanding at zero gives
\[
 m_x(V,g)=-\alpha_k g^2+O_k(\delta^2+g^3+e^{-c_kN}).
\]
Choose \(\varepsilon_k>0\) so the coefficient of \(\delta^2\) in the error is at most \(\alpha_k g^2/4\) whenever \(\delta\le\varepsilon_k g\). If also the winding error is \(o(g^2)\), the root is strictly negative and of order \(g^2\), uniformly in admitted terminal holonomy. In particular the result holds for \(g^2=K_0/\log N\) at any fixed \(K_0>0\) under this curvature bound. The theorem allows the position of the root to depend on the retained field and the choice of probe. It supplies a conditional finite-depth scalar estimate without an unconditioned Ward trajectory or a volume-uniform all-depth mass statement.

The same weak-curvature domain admits the [original composite-source estimate](conditional_composite_sources.md). Both apply to the actual conditional history without a restriction on terminal holonomies.

Human operator liukn-thp. OpenAI Codex derived and separately reviewed the atom comparison, gauge flattening, root estimate and source scope. Wilson–Majorana work under [Issue 119][issue] and [Stage 45][stage], from main 1393f147044ca7e3357b55e805cbdd4beca172c6. The canonical score is 40/100.

[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189
[correction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/193
[flat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/194

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
