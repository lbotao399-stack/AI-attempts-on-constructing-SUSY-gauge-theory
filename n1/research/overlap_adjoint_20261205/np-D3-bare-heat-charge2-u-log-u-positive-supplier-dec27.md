# Positive u log u coefficient in the literal bare heat charge-two row
Signed /root/945_scope_review, Dec 27. Conventional weak-coupling coefficient of Heat §1, NOT yet the actual fitted mass or continuum D.3.

Conventions. H=Γ H0, H0(p)=W(p)+iγ·sin p, W=−1+Σμ(1−cos pμ). Hermitian Euclidean γ. Raw link U=exp(g_C A^a T^a) in adjoint anti-Hermitian generators with −Σ T^a T^a=C_A I; choose the declared canonical free gauge covariance C^{ab}_{μν}(k)=δ^{ab}δ_{μν}/hat k² (Feynman) or transverse variant. g_C explicitly this raw connection coupling; change factors if physical β convention differs. Use the literal Heat §1 f_u(K)=exp(−2u√K), K=H², and Q(A)=1−Π (particle) or Π (hole), Π positive H projection. The two scalar charge-two readings coincide by reflection. At formal lifted p=0, H(0)=−Γ and Q0 is the corresponding chiral projector Pχ. Contract Q f_u(K) on Pχ with normalized internal color/spin trace, equivalent to reading the signed same-type pair using the fixed J_spin tensor (h² external factor left out). Its free value e^-2u. No use of physical AP p=0 mode or evaluation of full interacting massless integral.

The following is the g_C² coefficient of the Gaussian weak model, after dividing by free e^-2u. Expand K(A)=K0+g_C K1+g_C² K2+…, Q=Q0+g_C Q1+g_C² Q2+…. Free scalar K0(k)=1+w(k) where
 w(k)=2 Σ_{i<j}(1−cos k_i)(1−cos k_j)≥0.
At small k the literal midpoint Wilson vertex H0'(k,0)=[γμ cos(kμ/2)−i sin(kμ/2)] T^a. Its adjoint at reversed slot in K1=H0†H0'+H0'†H0 yields
 K1_{aμ}(k,0)=−i[γ·k,γμ]T^a/2+O(|k|²).
This follows from canceling the two constant γ terms of H0(0)=−I and then Wilson sine term subtracting kμ from γ·k γμ. K1(0,k) is the reflected adjoint. Therefore the normalized scalar factor
 S(k)=tr_{Pχ} Σ_{a,b,μ,ν} C^{ab}_{μν}(k) K1_{aμ}(0,k)K1_{bν}(k,0)
      =3 C_A+O(|k|)
uniformly in direction: squared commutator gives |k|²−kμ² times −(T^a)², and its longitudinal contraction vanishes. This leading scalar is strictly positive for either chirality.

The two K1 insertions contribute exactly the divided second difference
 I_u=∫_{BZ} d⁴k/(2π)^4 S(k) F_u(w(k)),
 F_u(w)=[e^{-2u(√(1+w)−1)}−1+u w]/w²,
with continuous value at w=0. No extra 1/2 because K2 is the Taylor coefficient and analytic matrix second-order term is f^[2] K1K1. Convexity makes F_u≥0 for w≥0. Near zero k=rθ, let a(θ)=½Σ_{i<j} θ_i²θ_j². Then w=r⁴a(θ)(1+O(r²)) uniformly direction, including vanishing axes. The sphere integral of a^-1(1+|log a|) is finite: its zeros are the six axial pairs and it behaves quadratically in three transverse angular coordinates. Outside a small origin ball, zeros of w only the axes, with w comparable to squared transverse distance; thus ∫_{outside}1/w finite. Since F_u(w)≤u/w, this region costs O(u).

Inside the ball write h_u(w)=[e^{-uw}−1+uw]/w²=u² φ(uw), φ(x)=∫_0^1(1−t)e^{-tx}dt. Replacing F_u by h_u costs pointwise ≤C u e^{-cuw} by 2(√(1+w)−1)=w+O(w²); integrated O(u). The logarithmic derivative of h_u is bounded in absolute value by a universal constant times h_u (from φ integral or closed formula), so replacing w by r⁴a costs O(r² h_u), integrated O(u) using h_u≤u/w and angular integrability. Replacing S by 3C_A costs O(r h_u), likewise O(u). For each angle,
 ∫_0^{r0} r³ h_u(r⁴a)dr =u/(4a) ∫_0^{u a r0⁴} φ(x)dx
                           =u/(4a)[log(1+u a r0⁴)+O(1)].
Subtract log u; the remainder is bounded by C+|log a| uniformly u≥1. Angular integration yields
 I_u = c_heat u log u+O(u),
 c_heat = [3 C_A/(4(2π)^4)] ∫_{S³} a(θ)^-1 dΩ(θ)>0.
This is exact leading asymptotic; angular degeneracy controlled rather than assumed isotropic k⁴.

All other weak2 terms in the bare PROJECTED heat scalar are lower order. Single K2 term f_u'(1)=−u e^-2u times bounded bare local K2 Gaussian integral is O(u) after dividing e^-2u. Q1 f^[1] K1 cross has bounded projection vertex (free Wilson gap), one K1=O(r), and covariance O(r^-2). Normalized |f^[1]|≤C min(u,1/w). Radial bound ∫r² min(u,1/(a r⁴))dr ≤C u^{1/4} a^-3/4, angular integrable; away origin w transverse quadratic gives finite ∫1/w. Q2 term f_u(1) uses bounded sign derivatives and integrable gauge covariance, O(1). The paired expectation may carry gauge-independent source-free denominator corrections, which cancel at this weak coefficient; cubic gauge tadpole with one gauge derivative has f^{abc}δ^{bc}=0, as in the earlier literal master audits. This proof concerns the bare heat row, not a many-generation amputated source. In particular no extra heat-independent μ normalization correction of order u log u has been assumed; it must be reviewed in actual fit.

Conclusion for conventional coefficient: c(u,g_C)=e^-2u[1+g_C²(c_heat u log u+O(u))+higher weak grades at fixed u]. It is tempting to conclude fitted m_N is more negative than −e^-2u by this amount. That conclusion requires a SAME-HISTORY source coefficient theorem. The dominant momenta satisfy u^-1/4 ≪|k|≪1 and include growing number O(log_L u) of high-pass scales; true flat projected pair transfer at zero external momentum has exact L engineering. Need prove (i) actual joint gauge covariance recombines these hard shells at the original bare start with common β, (ii) literal heat row and all occupied end/gauge derivative/contact contributions are kept with same scalar inverses, and (iii) all other generated charge-two terms are o(g_C² u log u) after normalization (open end variation soft poles must be bounded, not assumed). Prior native finite-age weak model and exact gauge Schur are possible suppliers because u~log² y and age~loglog y, but separate heat source normalization is necessary. If this coefficient does transfer, the old pointwise-positive uniform mass interval is genuinely exceeded, and the tangential local curvature mass family with α=O(u) only has O(g²u) correction range—not automatically enough. No claim of actual sign, positive comparison, D.3 or mass gap.
