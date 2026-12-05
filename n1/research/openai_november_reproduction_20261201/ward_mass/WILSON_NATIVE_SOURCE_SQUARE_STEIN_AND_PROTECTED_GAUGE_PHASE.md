# Native coupled-block source-square Stein control and the protected gauge-action phase

Scope: the complete native Wilson–Majorana AP polynomial rows, original weights and unmarked Wilson factor, no overlap transfer. The primary concrete fixture is the genuine two-free-leaf conditional at clocks 5,6 at \(N=36,m=-1/2,\beta=4\log36\), with both original fixed marks at clocks 0,11 and common gauge source frame. The Bethe-like adjoint/frozen-sea approximation is **not** used. These are conditional estimators and a local protected-response constraint; no unrestricted Ward sign, physical tuned mass, or score is claimed.

## Geometry and preserved measures

Keep the original native aligned physical marks and use their actual free clock \(5,6\) same-bond spatial links \(x,y\). This is the coupled pair in the pinned `WILSON_COUPLED_PAIR_QUADRATIC_PHASE_PROJECTION`: translate the bond off the transverse retained roots, so both links are genuinely free at coarse products held fixed, with the clocks lying in neighboring first-block cells. Each edge has five identity staples and shares its actual sixth temporal plaquette. The exact factor is
\[
 dW_\beta=Z_\beta^{-1}\exp[\beta E(x,y)]\,d\sigma(x)d\sigma(y),
 \qquad E=5x_0+5y_0+x\cdot y.
\]
Only the reference Haar variables factor. The Ward rows \(F_j\) are the full original signed AP source outcomes, including their actual effects from both varying links; the fermionic integrand is never factored. On the displayed isolated aligned fixture the original literal, undressed fundamental marks and the checker convention differ at most by a fixed common nonzero radial factor on all signed current rows; use the literal rows for the chosen reference weights. The entire argument is homogeneous in the coefficients, so it does not infer equality of absolute laws for two different dictionaries. A pair of source-free varying spectator links contributes adjoint \(R(q)-1\); the keeper's two endpoint rank bounds give bounded-degree real polynomials \(F_j\) on the two spheres (degree at most four per leaf here; any fixed bound is enough below).

Keep whichever absolute reference actually belongs to the calculation:
\[
 Y_j=\lambda_j F_j,\quad A=\sum_{j\ {\rm included}}|Y_j|,
 \quad a=E_{W_\beta}A,\quad d\nu=A\,dW_\beta/a,\quad
 H=\sum_{j\ {\rm included}}Y_j^2,\quad h=E_{W_\beta}H .
\]
Assume only \(a>0\). No positive vacuum, inverse on varied fields, or positive vacuum coefficient is required. One included analytic row is not identically zero, so \(A>0\) Haar almost everywhere. We use exact signed vacuum \(I_v=E_W F_v\) only if forming a physical contrast which already requires \(I_v\ne0\). Such a contrast is \(D=F_j-(I_j/I_v)F_v\); alternatively take any exact mean-zero linear combination of measured rows. These formulas do not imply a nonzero signed reference from \(a>0\). All true source means are still integrated prior to forming the independent-history Ward quadratics.

The conditional result is also valid with the exact shared-solved same-coarse-product pair \(s=(xy)^{-1}\) at a frozen exterior with all three stars disjoint and identity staples (as in the native length-nine product fixture at fixed \(N=36,m=-2/11\)). There \(E=6(x_0+y_0+(xy)_0)\) is itself interacting, because of the shared solved leaf. Degree is now counted after actual substitution of \(s\), and is still fixed. The stable gauge-score coefficients below are stated for the adjacent-leaf geometry; the corresponding shared-solved Taylor polynomial follows with its own \(E\). The two mass scopes are separate, and neither is the near-pole \(m=-1/2592\).

## 1. Exact source-zero-safe controls with local conditional martingale structure

Let \(k=x,y\), use the unit round sphere metric, and define the actual weighted link divergence \(S_{\beta,k}V=\operatorname{div}_k V+\beta\,\nabla_k E\cdot V\). Then for every smooth tangent vector field,
\[
 \int S_{\beta,x}V\,dW_\beta(x\mid y)=0
\]
as a function of the fixed partner \(y\), and similarly with the leaves interchanged. For a real feature \(p\), let
\[
 g_{k,p}=-\beta^{-1}S_{\beta,k}(H\nabla_k p).
\]
The total correction can be any linear combination \(\sum_{k,\ell}b_\ell g_{k,p_\ell}\) with coefficients depending only on the frozen exterior of the pair and its parameter values. Dividing *each term* by \(A\) gives an exact \(\nu\)-conditional mean zero given the partner (and given the fixed exterior). The warp of the true \(A\)-tilted conditional cancels by the same \(A\) in the denominator. Thus it can be sampled as a genuine martingale difference on each true ordered full-\(A\) heatbath update even with a coupled partner. A coefficient multiplying only the \(y\)-term may be measurable in \(x\), but should then be recalibrated in that conditional; in general it cannot be inserted in both directions as if exterior-measurable. The construction does not assert that the actual physical row's predictable drift is zero.

The local algebra is zero-safe:
\[
 |H|/A\le\sqrt H,\qquad
 |\nabla_k H|/A\le2\big(\sum_j|\nabla_k Y_j|^2\big)^{1/2}.
\]
All numerators \(g_{k,p}\) are polynomials for the features used below. They vanish at an actual common zero of the included rows, even if the extra physical vacuum or marked response is nonzero there. Ratios are defined as zero at these zeros. No derivative of the nonsmooth \(A\) occurs and \(\nu\) itself is unchanged. Replacing a target row \(F_j\) by \(F_j-q_j\) with such a control preserves its conditional and integrated signed means exactly. If coefficients vary measurably with a later exterior chart, the outer tower remains exact whenever these controls are integrable; no factorization across steps or nonzero marginal determinant is inferred. Products of independent integrated means forming original \(P,\widehat\delta\) are then preserved; a within-history product need not be.

For any ordered feature basis \(\mathbf p\), the moment map of the total correction \(q=\sum_{\ell,k}b_\ell g_{k,p_\ell}\) is the positive Dirichlet Gram:
\[
 E_W[\mathbf p\,q]=G b,\qquad
 G_{ij}=\beta^{-1}E_W[H\sum_{k=x,y}\nabla_k p_i\cdot\nabla_k p_j].
\]
This uses integration by parts in the **actual coupled** Wilson factor. For example take any exact mean-zero contrast \(D\) and \(B=E_W[\mathbf p D]\). Removing its entire estimator phase component means \(E_W[\mathbf p(D-q)]=0\), equivalent to \(\operatorname{Cov}_\nu(\mathbf p,(D-q)/A)=0\), without computing the possibly nonsmooth \(\nu\) feature centering. The original physical phase moment \(B\) itself is unchanged as a property of the underlying physical row; the subtracted term must be restored for a physical intervention. Previously the actual mixed quadratic phase moment of a native first row on this pair was already found nonzero. No sign is assigned here to any as-yet-unmeasured *energy-directed* linear combination of its moments.

## 2. Uniform true-\(A\) thermal scale, with arbitrary physical coefficient magnitudes

Use the six scaled local phases \(\xi=\sqrt\beta x_0\vec x,\eta=\sqrt\beta y_0\vec y\). Let \(p\) comprise their six linear and 21 degree-two monomials excluding the constant. For this fixed geometry and bounded degree,
\[
 a\asymp\sqrt h,\qquad c h I\preceq G_p\preceq C h I,\qquad
 \|q/A\|_{L^2(\nu)}\le C\sqrt h\,|b|.
\]
Constants are independent of \(\beta\ge1\), of the actual row coefficients, and of a common nonzero raw normalization. They may depend on the fixed polynomial degree and the geometry. These are *conditional* estimates, not bounds for varying the whole exterior.

Here are details, including why small simultaneous row coefficients do not break the Gram. Write \(r=(|x-1|^2+|y-1|^2)^{1/2}\). The exact identity
\(11-E=(5/2)r^2+|x-y|^2/2\) gives two-sided bounds \( (5/2)r^2\le11-E\le(7/2)r^2\). Similarly on the solved pair \(18-E=3r^2+3|xy-1|^2\) lies between \(3r^2\) and \(9r^2\). Thus the actual Wilson factor has its unique saddle at the identity pair, with \(Z_\beta e^{-\beta E_{\max}}\asymp\beta^{-3}\) by elementary Haar balls and Gaussian tails. The moments of \(1+t\), \(t=\sqrt\beta r\), are uniformly bounded to every fixed order.

Use the usual positive-scalar stereographic chart \(u=\vec x/(1+x_0)\), likewise \(v\), and real coordinates \((s,z)=\sqrt\beta(u,v)\). On a fixed small cube about 0 the pushforward \(W_\beta\) density is bounded above and below by fixed constants, because \((s,z)\) are the genuine coordinates and Haar Jacobian has scaling \(\beta^{-3}\). A fixed bidegree-\(D\) sphere polynomial \(Y\) becomes a polynomial numerator \(P_\beta(s,z)\) of bidegree at most \(2D\) divided by \((1+|s|^2/\beta)^D(1+|z|^2/\beta)^D\). On the cube fixed-degree polynomial \(L^1,L^2\) and coefficient norms are equivalent, with denominators bounded above and below. Globally
\[
 |Y|\le C\|P_\beta\|_{\rm coeff}(1+t)^{4D},\qquad
 |\nabla Y|\le C\sqrt\beta\,\|P_\beta\|_{\rm coeff}(1+t)^{4D}.
\]
For each near hemisphere this follows by differentiating the rational chart, whose metric is \(4(1+|u|^2)^{-2}du^2\). On a far hemisphere use the global bound \(C\beta^D\) on that factor and likewise for derivatives along any great circle: a degree-\(D\) sphere polynomial restricts to a trigonometric polynomial of degree at most \(D\), whose derivative sup is bounded by a degree-only multiple of its sup. The factor \(\beta^D\) is absorbed by \((1+\sqrt\beta|x-1|)^{2D}\) there. If only the partner is far, the first factor can still be differentiated in the near chart. All estimates thus include antipodal regions; no conditional restriction is discarded. It follows that \(h\) is equivalent to \(\sum_j\|P_{\beta,j}\|_{\rm coeff}^2\), and \(a\) to its square root. The same envelope and \(a\asymp\sqrt h\) bound every fixed moment of \(1+t\) under the true \(A\)-law uniformly.

For the Gram lower bound take both the normalized combined \(P_{\beta,j}\) coefficient vectors and a unit feature coefficient vector on their compact spheres, and use the cube integral and the actual rescaled metric. All phase feature functions on the cube, after the \(s,z\) change of variables, are smooth in \(b=\beta^{-1}\in[0,1]\), with derivatives. At \(b=0\) the phase coordinates are \(2s,2z\). At every \(b\in[0,1]\) they have invertible Jacobian at the origin, so a nonconstant linear/quadratic polynomial of the phase coordinates cannot have gradient identically zero on the cube. The combined nonzero polynomial \(H\) is positive off an analytic null set there. The limiting compact normalized product integral has a strictly positive minimum. This argument does not assume any lower bound on an individual row or on a signed Pfaffian. The Gram upper bound follows from the polynomial moment estimates. For \(q/A\), expand its weighted divergence into \(H\Delta p+(\nabla H+\beta H\nabla E)\cdot\nabla p\). The two ratio inequalities at source zeros, \(|\nabla E|\le Cr\), and the thermal envelopes of the feature derivatives (\(\nabla p/\sqrt\beta,\Delta p/\beta\) bounded by fixed powers of \(1+t\)) give \(|q/A|\le C\sqrt h\,|b|(1+t)^M\). The true-\(A\) moment bound proves the claim. In particular, for any specified output phase moment vector \(m=Gb\), its required correction and its two individual conditional pieces satisfy \(\|q/A\|_{L^2(\nu)}\le C|m|/a\). This is a relative guarantee on the correction, not an assertion that a target ratio with an *excluded* denominator has bounded estimator variance.

## 3. One thermal direction is the true gauge score; attempting to erase it while protecting response is expensive

Return to the adjacent pair and write the genuine scaled Wilson-action score direction
\[
 p_E=\beta(11-E),\qquad
 L\cdot p=3|\xi|^2+3|\eta|^2-\xi\cdot\eta,\qquad
 p_*=\beta(p_E-L\cdot p).
\]
Centered gauge scores differ from \(-p_E/\beta\) only by the deterministic mean. This is **the original Wilson exponent**, not \(|F|\) or a model energy. With \(X=\sqrt\beta\,\vec x,\ Y=\sqrt\beta\,\vec y\), the rescaled limit of \(p_*\) about the positive joint saddle is the genuine nonzero quartic
\[
 \tfrac{15}{4}(|X|^4+|Y|^4)
 -\tfrac14|X|^2|Y|^2
 -\tfrac12(|X|^2+|Y|^2)\,X\cdot Y .
\]
Indeed \(x_0=1-|X|^2/(2\beta)-|X|^4/(8\beta^2)+O(\beta^{-3})\), and likewise for \(y\), \(\xi=x_0X,\eta=y_0Y\). The remainder \(p_*\), its first scaled derivatives and its scaled Laplacian are bounded by fixed powers of \(1+t\) globally: on the near chart this is the Taylor remainder after the degree-two cancellation, and on the far chart factors of \(\beta^2\) are absorbed by \((1+t)^4\). On the small scaled cube the cancellation and extension at \(b=0\) hold with all indicated derivatives. At each finite \(\beta\) no linear combination of \((p,p_*)\) is constant on the pair unless trivial: \(p\) is separately center-even on each sphere, whereas \(p_E\) is not; real-analytic continuation from the cube gives this test on the full connected pair. At \(\beta=\infty\) the quartic is independent of the linear and quadratic phases. Thus the previous compact proof applies to the stabilized basis \((p,p_*)\), and its Gram divided by \(h\) stays uniformly well conditioned even at source zeros. In the raw basis \((p,p_E)\) the triangular change of basis has least singular value comparable to \(\beta^{-1}\), so the Gram has least eigenvalue comparable to \(h\beta^{-2}\); this is not fixed by improving the old vacuum margin.

There are two distinct meanings of “preserve response”:

1. To keep the **frozen-estimator Wilson coupling covariance** unchanged at this base point, require \(E_W[p_E q]=0\) as well as \(E_W q=0\). The row covariance with the true \(E\) is then unchanged under the original Wilson tilt with the estimator held fixed. If one also removes *all* phase moments \(B=E_W[pD]\), necessarily \(E_W[p_*q]=-\beta L\cdot B\). No smoothness assumptions on a candidate correction are needed for the lower bound
\[
 \|q/A\|_{L^2(\nu)}\ \ge\ c\beta |L\cdot B|/a ,
\]
by Cauchy–Schwarz with the uniformly bounded true-\(A\) \(p_*\) second moment. The stabilized divergence construction gives a matching upper to within the ordinary layer, \(C(|B|+\beta|L\cdot B|)/a\). A stable exact variant instead chooses \(m_p=B-L(L\cdot B)/|L|^2\) and \(m_*=0\), removes all components perpendicular to the known native energy direction, and leaves that direction as a genuine measured predictable estimator contribution. Its relative correction is \(O(|B|/a)\). This does not assert that \(L\cdot B\) is numerically nonzero on the finite current fixture (the known nonzero mixed component does not by itself prove that).

2. To keep the **physical differentiated integrated row** unchanged along the actual coupling or mass parameter, one may remove *all* phase moments at each parameter and transport the correction, including its explicit parameter derivative. The exact local identity, also when \(V\) and \(E\) depend on other physical parameters, is
\[
 (\partial_\beta+E)S_{\beta,k}V=S_{\beta,k}(\partial_\beta V+E V)
\]
for the fixed \(E\) of this Wilson family. More generally for a positive weight \(w_\theta\), with \(s_\theta=\partial_\theta\log w_\theta\), use \(S_{w,k}=\operatorname{div}_k+\nabla_k\log w\cdot\) and replace \(E\) by \(s_\theta\). It follows either by the product rule for divergence or by differentiating \(wS_{w,k}V=\operatorname{div}_k(wV)\). In normalized notation \(E_W[\partial_\theta q]=-\operatorname{Cov}_W(q,s_\theta)\), exactly the term lost if one reads a measured physical slope from a frozen controlled covariance alone. \(V\) includes all parameter dependence of \(H,b,p,\beta^{-1}\), and this statement applies on the open set with its nonzero conditioning denominators; mass changes are in the original Pf/source coefficients, not in a spurious fixed-history independent mass law. The independently integrated determinant and Ward ratio therefore inherit exactly the original derivatives on nonsingular channels. The pure-divergence conservation is not a claim that pointwise parameter derivatives of \(q/A\) remain bounded at zeros; differentiate raw numerators, and if required use a higher power of \(H\) in \(V\) before differentiating.

The construction separates known conditionally centered estimator controls from a true gauge derivative on two bona fide coupled blocks. It supplies no nonzero physical Ward denominator margin, no bound for an arbitrary changed coarse exterior, no general autonomous cancellation of signed phase drift, and no canonical score change.

## 4. Exact replay

The companion JS program uses exact integer polynomial arithmetic and rational sphere monomial moments. It checks formal Taylor coefficients of the **actual \(E\)** in conditional integration by parts, the same-historical weight derivative contact, even-source and finite-degree algebra, the shared-solved alternative, and explicit arithmetic of the adjacent-pair quartic cancellation. The physical AP data are the earlier pinned actual paired-cofactor data, not a numerical sourcing claim from these structural fixtures. All non-asymptotic analytic estimates above follow by the actual saddle weight and finite-dimensional norm comparisons, independently of replay.

### Predictor discipline for a coupled refresh sequence

At each leaf refresh, freeze all coefficients using only the pre-refresh history and the nonrefreshed leaves. This includes fits from an independent pilot and fits using already fixed exterior data. Conditional on that history the refreshed law is the true tilted Gibbs conditional, so the correction increments are martingale differences. Cross terms between chronologically distinct increments vanish in the second moment, without assuming independent leaf draws; the variance budget is the sum of the conditional second moments. This does not say that the physical signed row increments are martingale differences. Fitting coefficients from the same newly drawn leaf and then applying its correction invalidates that argument. Similarly, multiplying two corrected row estimates from one history can add a covariance; independent replicas or an explicit covariance correction are still needed for the physical products of integrated means.

For frozen physical rows, the exact relation of the protected phase to the physical ratio derivative is
`β ∂β(I_j/I_v) = −[L·B_j + β⁻¹ E_W(p_* D_j)] / I_v`,
where `D_j=F_j−(I_j/I_v)F_v`. This follows directly from the centered Wilson score and the definition of `p_*`. The leading quadratic covariance is not by itself the sign of the derivative at a specified finite stiffness; the displayed quartic term must remain.

### The protected covariance is present on the actual $N=36$ heavy fiber

The standalone directed fixed-point replay `check_n36_protected_energy_covariance.mjs` ran to completion. It uses 1,225 original native cofactor solves on the 35×35 grid, three off-grid reconstruction checks, and whole-sphere tilted Wilson degree-eight moments. The global sphere lifting of the quadratic phase uses only multiplication by `|x|²=|y|²=1`; no chart truncation. It forms `I_j=E_W F_j`, `I_v=E_W F_v`, and the exact six contrasts `D_j=F_j−(I_j/I_v)F_v`. In native replay order the six signed intervals all exclude zero; decimal values of `10^17 L·B_j` are approximately `[4.4874966897, 1.1497117165, −5.9071619231, −2.5093457350, 2.7902125420, 1.2216123213]`. Here `I_v≈0.9782833688` and the vacuum-normalized phase mean is approximately `2.7669716485`. The result is only for the clock-5/6 spectator conditional $N=36,m=-1/2,β=4\log36$ at the explicitly archived outside roots. It does not determine the sign after averaging all exteriors, nor the finite-β derivative sign without the separate quartic term above. The conditional signs agree with the original P<0 and δ>0; they do not imply either ambient sign or score improvement.
