# B02 native second thermal coefficient on spatial-profile nulls

This continues B02_INTERIOR_NULL_FIRST_THERMAL_CORRECTION_0642.md on the actual capped \(2^3\times T\), fixed even \(T=2m\ge4\), literal AP massless donor, and its ordered dual-top probe. Fix finitely many half spatial profiles at scale \(\varepsilon=\beta^{-1/2}\) agreeing on both cut-adjacent slices and their frames. In spatial tree gauge use the actual covariantly constant normalized spatial source rows. The source has the same two positive-side spin axes, \(\gamma_4=-1\) on ordinary seam (positive slice 1) and \(+1\) on wrapping AP seam (positive slice \(m\)). The corresponding negative-side times are 0 and \(1-m\). No alternate gauge weighting or inverse Pfaffian is used.

## Original-law coefficient with no subleading measure derivatives

As in the preceding calculation, remove the same positive two-cut saddle scale and exact positive **half-only** factors. Top gauge factors are legitimate here because the true ordered fermion numerator is the four-slot Pfaffian, with no further \(\operatorname{Pf}(CD)\) in the numerator; the physical common denominator is unchanged. The internal sheet measures under this convention are individually normalized and the two crossing sheet measures remain **unnormalized**. Their actual finite-\(\varepsilon\) laws are the Wilson and smooth collar sheet integrals, not their normalized surrogates on the cuts. Write their product as \(\mu_{\varepsilon,ab}\). In particular the internal anchor histories do not have a common law across differing profiles.

Use the exact rooted sheet chart \(g_{t,x}=h_t\exp(\varepsilon \xi_{t,x})\). Its normalized internal and unnormalized cut limits \(\mu_{0,ab}\) are the original Gaussian-Haar laws: for each sheet the quadratic action is
\[
 \tfrac12\sum_{e=(x,y)}
 \big|\operatorname{Ad}_{h_t}(\xi_{t,x}-\xi_{t,y})
      +\operatorname{Ad}_{h_t}B_{t+1,e}-B_{t,e}\big|^2
\]
with the original per-face multiplicities and root \(\xi_{t,o}=0\). Retain the true leading Haar and collar constants on cuts; they are common to the profiles. Let \(J_\varepsilon\) denote the full ordered Grassmann coefficient. Its constant and linear terms \(J_0,J_1\) depend only on the two cuts pointwise. Thus their exact expectations \(\mu_{\varepsilon,ab}(J_0+\varepsilon J_1)\) are **identical for every pair**, at each finite \(\varepsilon\); both retained cut laws agree because cut endpoints are identical, and the half internal laws have mass one. There is no separately omitted collar or gauge-law Taylor term. For coefficients with \(\sum_a c_a=0\), the physical reduced null quadratic form therefore has the exact leading expression
\[
 \sum_{ab}\overline c_a K_{ab}(\varepsilon)c_b
 =\varepsilon^2\sum_{ab}\overline c_a\,\mu_{0,ab}(J_2)c_b+o(\varepsilon^2).
\]
This follows from the pointwise polar expansion and uniform fixed-cutoff Gaussian domination on the rooted charts; smooth original overlap-kernel derivatives are bounded on the admitted compact collar, and the off-chart region has exponentially small mass after the common two-cut rescaling. At this order no differentiated law is needed because the lower coefficients cancel under the exact finite-\(\varepsilon\) laws before taking the limit.

## Exact compressed polar reader and ordered Pfaffian

Expand the actual Wilson operator \(X=X_0+\varepsilon Y+\varepsilon^2 Z+\cdots\). Let \(P\) be the spatially uniform sector, \(U=X_0|_P\), \(A_0=X_0^\dagger X_0\), \(A_1=X_0^\dagger Y+Y^\dagger X_0\). The compressed \(U\) is the unitary forward AP color shift on the negative temporal chirality and its adjoint on the positive one (with the same Wilson minus sign). On the three nonconstant spatial Fourier shells the actual \(X_0=b-S_\chi\), \(b=2,4,6\), where \(S_\chi\) is the original, anchor-weighted AP temporal shift or its adjoint. All its anchor history is retained. Define
\[
 g_1(\lambda)=\frac1{\sqrt\lambda(1+\sqrt\lambda)},\qquad
 g_2(\lambda)=\frac{\sqrt\lambda+2}{2\sqrt\lambda(1+\sqrt\lambda)^2}.
\]
The second spatial-constant polar coefficient is
\[
 \begin{split}
 P V_2P={}&\tfrac12(Z_{PP}-U Z_{PP}^\dagger U)+\mathcal R,\\
 \mathcal R={}&-P Y g_1(A_0) A_1P+
 U\big[P A_1g_2(A_0) A_1P-\tfrac12 P Y^\dagger YP\big].
 \end{split}
\]
Indeed expand the actual positive resolvent in \(V=X\,\pi^{-1}\int_0^\infty s^{-1/2}(A+s)^{-1}ds\). Since \(A_0|_P=I\), the once- and twice-pinned integrals are \(g_1,g_2\); for the second, differentiate \(1/[\sqrt a\sqrt\lambda(\sqrt a+\sqrt\lambda)]\) negatively at \(a=1\). The remaining direct \(A_2\) contribution carries integral \(1/2\), giving the displayed direct tangent and the \(Y^\dagger Y\) term. All \(P\) and nonconstant transitions in \(\mathcal R\) are present.

Both nonprimitive Pfaffian products have zero **second** coefficient here, rather than being discarded. The compressed first derivative \((Y_{PP}-U Y_{PP}^\dagger U)/2\) has two support rules. A spatial Wilson first tangent flips temporal chirality and is time-diagonal; left and right multiplication by the two opposite chiral shifts leaves its time support diagonal. A temporal first tangent is chirality-diagonal and stays on the same directed shift; it is the tangent of the true unitary weighted shift itself. Thus the crossed mixed entries (negative 0 to positive \(m\), and negative \(1-m\) to positive 1) vanish at first order, since their chiralities differ and their times are distinct. For same-half Majorana entries, \(C\) flips the left chirality: the positive pair \(1\to m\) then uses the backward \(+\) shift (from row 1 to column 0, not \(m\)); the reflected negative pair \(0\to1-m\) uses the forward \(-\) shift (from row 0 to column 1, not \(1-m\)). These are zero in the zeroth **and** first coefficients, including \(T=4\). The fixed charge identity here is \(R^T C=\gamma_4\) for the mixed rows and \(\gamma_4^T C=-C\gamma_4\) for the same-half rows. No sign is inferred from a square root of a determinant.

In the full ordered four-slot Pfaffian, the primitive product is therefore the only order-two product. Write the exact donor-relative seam matrices \(b_i=b_{i,0}+\varepsilon b_{i,1}+\varepsilon^2 b_{i,2}+\cdots\), in the same negative-to-positive orientation, \(b_0=-V_{0,1}^{(P)}\) and \(b_1=(V_{m,1-m}^{(P)})^T\) in the two-chirality convention of the native probe. Its coefficient is
\[
 J_2=\tfrac13\operatorname{tr}\!\big(
 b_{0,2}^{T}b_{1,0}+b_{0,1}^{T}b_{1,1}+b_{0,0}^{T}b_{1,2}\big).
\]
Here the displayed trace uses the actual common calibrated color tensor; for an arbitrary shared seam frame apply the same fixed four-slot tensor contraction. Each direct \(Z\) spatial contribution preserves or flips chirality but is time-diagonal; in the same-chirality primitive entry the shift-composed term moves by two time sites, not the required one, even at \(T=4\). A direct \(Z\) temporal term is on a single oriented sheet; its surviving primitive entry is on the cut itself. The first-first product and direct terms (as well as any common endpoint frame variations) are consequently cut-local. **For the null coefficient one may form \(J_2\) solely from \(\mathcal R\) in \(b_{i,2}\)**. The formula gives an exact reduced expression and no claim about its sign for a general family.

## Remote-profile nulls with an actual Haar reset

There is a further class with a vanishing coefficient. Suppose the half profiles agree on the radius-four temporal neighborhoods of both cuts, including endpoint data of each sheet used within those neighborhoods. Also suppose a spectator internal sheet outside both neighborhoods has a common flat spatial endpoint for all pairs. Its leading rooted anchor is genuine Haar, independently of the other sheets, because after rooted Gaussian translation that sheet's quadratic anchor weight is constant: its transverse forcing norm is \(\|B_{\perp}\|^2\) or \(\|\operatorname{Ad}_h B_\perp\|^2\) when the other endpoint is flat. Its shape can be integrated out.

In a primitive entry of \(\mathcal R\), both end vertices live within the stated neighborhoods simply by supports: \(Y\) has temporal distance at most one, \(A_1\) at most two, and the left \(U\) one. The \(Y^\dagger Y\) term is local; the only other anchor dependence between those endpoints is through the multiplier of the weighted cyclic shift \(S_\chi\). For any pair of endpoints in that local interval, gauge-conjugate the shell by time-site rotations equal to the identity throughout the interval and chosen successively on its complementary arc. This transforms only its exterior weights, leaving a single exceptional bond carrying the ordered exterior transport. The resulting end-to-end matrix element depends only on this transport and the original local interval. Equivalently every winding of the exact Green carries the same based holonomy; no cutoff on winding is imposed. Varying the spectator anchor with all other variables fixed makes that total exterior transport Haar by left and right invariance (or inversion in the adjoint shift). Hence the Haar average of this matrix element is independent of the other remote anchors. The second zeroth-order seam factor is local and independent of the reset sheet. This argument applies to each primitive seam contribution separately; it does not claim factorization of a product of two nonlocal returns. Since local sheet laws agree across the pairs, the average coefficient is common to all \(a,b\), and the null quadratic form above is \(o(\beta^{-1})\) on this subfamily. If a radius-four neighborhood wraps around or no such spectator exists, this last specialization is not asserted. In families with no Haar reset the conditional native holonomy distribution remains part of the exact sign problem.

The executable replay independently solves the matrix square-root Sylvester series over rational reductions and checks the two multiplier formulas and the AP chirality/time supports, including the \(T=4\) orientation edge case: 32,122 exact checks. These validate the algebra and support but not a completed Haar integration for arbitrary profiles. No cofinal bound, reflection positivity generalization or score change is obtained.


## Distant winding is exponentially weak in this coefficient

Even with no Haar reset, if profiles agree on those local neighborhoods, only genuinely winding terms can distinguish their anchor laws in \(J_2\). On \(P\), \(g_1(1),g_2(1)\) are constants and there is no winding. On each \(b=2,4,6\) shell, regard either multiplier as \(g_\ell(b^2+1-b(z+z^{-1}))\) in the spectral torus variable of the actual shifted unitary. On \(3/4\le |z|\le4/3\),
\[
 \operatorname{Re}[b^2+1-b(z+z^{-1})]\ge b^2+1-25b/12>0 .
\]
The principal analytic square root and inverse denominators are uniformly bounded on this fixed compact annulus. The Laurent coefficients are bounded by \(C(3/4)^{|k|}\) by the Cauchy formula. Local endpoints lie in a common interval of diameter at most ten in the lifted time coordinate. Any shift power connecting both through the complementary winding arc has \(|k|\ge T-10\); short connecting powers only use that local interval. All actual transported factors have norm one. Thus the part of the second coefficient that can feel remote anchors is \(O((3/4)^{T-10})\) for \(T>20\), on sets of bounded native scaled spatial profiles agreeing in the local neighborhoods. The constants from the few local moments are uniform in \(T\) because the leading law factorizes into the same finite-dimensional sheets and the internal laws are normalized. The cut masses after their common saddle normalization are bounded independently of \(T\). In particular the signed null contribution from far interiors is at most \(C(3/4)^{T-10}(\sum|c_a|)^2\) at this coefficient level. This is not an actual running-coupling result: \(o(\beta^{-1})\) in the preceding expansion has only been justified at each fixed \(T\). The additional arithmetic support checks count 10,503 exact inequalities, separately from the 32,122 matrix/support comparisons above.
