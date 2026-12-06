# C07: exact native staple-centered Haar pairing, and fourth-order angular collar on thermal stars

This calculation applies across fixed exterior link fields, not just the three-link chart. It isolates the native overlap source, rather than an angular Wilson or collar asymmetry, as the main obstacle on locally thermal stars. The assertion is local in link space; it neither gives a probability of the local event in the physical weighted law nor proves an ambient sign.

Fix one link and all other links. In the fundamental SU(2) quaternion convention, write the six oriented staples as s_i so the actual plaquette scalar entering both Wilson and the canonical central collar is Re(q†s_i). If S=sum_i s_i is nonzero, put c=S/|S| and write s_i=c(a_i+b_i) with b_i imaginary, q=c(x+r ξ), x in [-1,1], r=sqrt(1-x²), ξ on S². Then sum b_i=0, sum a_i=|S|, and the six plaquette scalars are x a_i+r b_i·ξ. In particular the exact Wilson weight is independent of ξ, at every exterior and on both sheets. Link Haar measure in these variables is proportional to sqrt(1-x²) dx dσ(ξ); it is invariant under I(q)=c q†c. This involution is gauge-equivariant (ξ is conjugated at the right endpoint). If S=0 Wilson is constant and the exact pairing works with any fixed c, though the thermal estimates below concern S≠0.

Let p(q) be the real, **undivided**, saturated signed source coefficient (the actual Pfaffian with the ordered source insertion, not the inverse expression). It includes the actual AP overlap mass, P_U, and source/contact dependence whenever present. Let W(q) be the product of the six real collars, including zero off the allowed set, and treat Wp outside the collar as zero. For r fixed, on an orbit where both fillings are admitted set p_e,p_o=(p(q)±p(Iq))/2 and W_e,W_o analogously. The angular numerator is exactly the integral of W_e p_e+W_o p_o. If only one filling is admitted, this still holds with any extension of p to the excluded member, e.g. zero; the extension cancels from the identity. This uses the original orientation and involves no inverse or division by Pfaffian, so zeros and sign crossings do not invalidate it.

## Uniform thermal collar bound

Take a locally thermal staple exterior: each a_i>0 and |b_i|≤δ, hence 1-a_i≤δ². On the near-identity sheet take r≤r_* and δ≤δ_* with fixed r_*,δ_* small enough that all x a_i±r b_i·ξ lie in a compact interval around 1 inside the native collar's strictly positive neighborhood. Let h=log w there, where w is the original common smooth positive central collar written as function of plaquette scalar. Smoothness at scalar 1 follows from the even geodesic germ of a smooth SU(2) central function. Write y_i=b_i·ξ and W_0(x)=prod_i w(xa_i). Taylor's theorem (not small-index perturbation of the overlap donor) gives

\[
 L_\pm:=\log[W(c(x\pm r\xi))/W_0(x)]
   =\pm r\sum_i h'(xa_i)y_i+\tfrac12r^2\sum_i h''(xa_i)y_i^2
       +O(r^3\delta^3).
\]

The key extra cancellation is \(\sum y_i=0\), so \(\sum h'(xa_i)y_i=\sum[h'(xa_i)-h'(x)]y_i=O(\delta^3)\). The odd logarithm thus has size \(O(r\delta^3)\), and the even logarithm size \(O(r^2\delta^2)\) (direct paired second difference needs only the bounded second derivative). Exponentiating,

\[
 |W_o|/W_e\le C r\delta^3,\qquad
 |W_e/W_0-1|\le C r^2\delta^2 .
\]

The squared odd logarithm in the even factor is \(O(r^2\delta^6)\), already dominated. Constants depend on the chosen native collar and its local derivative bounds, not N, β, the exterior, or the source. In particular for r,δ≤K β^{-1/2} with fixed K the error is \(O_K(\beta^{-2})\), not \(O(\beta^{-1/2})\) or a generic first angular harmonic. Angular normalizing by the full affected collar preserves this rate. More explicitly, at fixed x compare with the genuinely uniform angular integration law:
\[
 \left|\int Wp/W_0\,d\sigma-\int p\,d\sigma\right|
 \le C r^2\delta^2\int|p_e|d\sigma
    +C r\delta^3\int|p_o|d\sigma .
\]
This is robust in the original signed-absolute scale, even if the unweighted mean is zero. It does not say the collar error is smaller than an arbitrarily tiny signed mean (in particular not necessarily the much smaller fixed-fiber interference from the 09:12 chart). On the actual collar's nonthermal portions the exact pairing remains valid, but not this estimate.

## What the uniform angular average measures

For any fixed exterior for which the actual saturated coefficient p(c(sqrt(1-|z|²)+z)) is C⁴ throughout a ball, the angular average is \(p(c)+(r^2/6)\sum_j\partial_j^2p(c)+O(r^4M_4)\). Here M₄ is the maximum fourth directional derivative on the ball; no uniform physical M₄ estimate is claimed. This follows from vanishing odd angular moments and E ξ_i ξ_j=δ_ij/3. On an invertible local patch with source rows unchanged by the mutable link (e.g. intercell and outside the source supports) write the complex raw p=Re(q_M R), q_M=Pf A and R=vᵀG u, G=A^{-1}; the rows u,v are the fixed values of the actual source, not substitutes. Setting T_j=tr(G A_j), the exact normalized Laplacian before real part is
\[
 q_M^{-1}\Delta(q_M R)=\sum_j\big[
   2v^TGA_jGA_jGu-v^TGA_{jj}Gu
   -T_j v^TGA_jGu
   +(\tfrac12\operatorname{tr}(G A_{jj}-G A_jGA_j)+\tfrac14 T_j^2)R
 \big].
\]
A_j and A_jj are derivatives along the physical quaternion coordinate, not along a linear fake link; all derivatives of the overlap and any contacts intrinsic to A enter. Where the original source depends on the link, use the raw saturated coefficient Taylor identity with its source derivatives rather than the displayed frozen-row expansion. The terms with T_j are Pf–source correlations, not optional normalization derivatives. This is a same-exterior identity, but it does not control p(c), the originally weighted saturated Hessian across thermal exteriors, or the true measure of exceptional local link fields. Those remain separate for C07.

Exact replay checks the scalar collar cancellation and all Pf and source derivative terms on small integral skew matrices; it is an algebra replay, not a simulation of native overlap dynamics or physical gate.

## Direct geometric thermal test on the actual field

Define \(D_e(q)=\sum_{p\ni e}(1-\tfrac12\operatorname{ReTr}U_p)\) on the actual configuration, in the Wilson scalar convention above. If \(D_e\le K^2/\beta\), then the local collar estimates apply to the original filling and its entire staple-centered angular sphere at the original \(x\), for large \(\beta\) at fixed \(K\). Indeed every \(\|s_i-q\|^2\le 2D_e\), and by Jensen \(\|S/6-q\|^2\le D_e/3\). Normalization gives \(\|c-q\|\le 2\sqrt{D_e/3}\), hence \(r\le2\sqrt{D_e/3}\) and each \(|b_i|\le\|s_i-c\|\le(\sqrt2+2/\sqrt3)\sqrt{D_e}\); all \(a_i>0\) and \(x>0\) once \(D_e\) is small. The exact angular orbit is therefore thermal without any artificial frozen exterior event or appeal to local independence. Deterministically \(\sum_e D_e=4E_W\), so \(\#\{e:D_e>K^2/\beta\}\le4\beta E_W/K^2\). This gives an exceptional fraction on all links under an action bound; it does not give a small bad fraction on a sparse preselected intercell subset, nor a relative current-weighted bound.
