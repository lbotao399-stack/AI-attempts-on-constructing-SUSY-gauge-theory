# Actual gapped Wilson overlap local axial density variation: canonical pair divergence and true link localization
Signed /root/u10_sector. Original physical overlap D=(1+Γ sign H)/2, actual full Wilson gap source and gauge support (b48862..., e0df2...), actual all-axis AP seams. Companion to finite rank/difference source 922f4c4e..., which covers rank-changing endpoints without a gapped interpolation. Here the actual differentiable gapped path is explicitly required. No identification with continuum anomaly/Noether current or score.

Let U(v), v∈[0,1], be a C¹ path of actual admitted link arrays (or original protected real chart with asserted true Wilson gap along path), H Hermitian negative-mass Wilson, H²≥λ>0 uniformly, P=(1+sign H)/2. This is positive-band projection of same actual Wilson operator. The local rank density q(x)=Tr_int P_{xx}−d_int/2, actual ν_f=−Σ f q. All derivatives finite matrix derivatives at true link arguments. A path connecting arbitrary distinct rank sectors cannot meet this hypothesis; use separate changed-link trace source for those comparisons.

## 1 Algebraic exact local variation
Differentiate P²=P: PdotP+dotP P=dotP and PdotP P=0. Put K=[dotP,P], K†=−K; then
  [K,P]=dotP P+PdotP−2PdotP P=dotP.
For site x, trace diagonal gives
   dot q(x)=Σ_y J(x,y),
   J(x,y)=Tr_int(K_xy P_yx−P_xy K_yx)=2 Re Tr_int(K_xy P_yx).
Cyclicity of the finite internal matrix trace gives J(y,x)=−J(x,y), J(x,x)=0. This exact real antisymmetric two-site current uses actual projections and derivatives, no fitted density and no assumption of pointwise zero variation. For any real site f:
   dot ν_f=−(1/2)Σ_{x,y}(f(x)−f(y)) J(x,y).
In particular constant f has derivative zero as true gap/rank condition. No arbitrary global index subtraction.

## 2 Actual true gauge-link variation is localized
Uniform exponential resolvent rows for H²+s² as in b1313f47: H² finite hop ≤2 and true gap λ, weighted conjugation small by fixed rate. sign H=(2/π)∫H(H²+s²)^−1 ds. Differentiate at this actual gapped path:
  dotP=(1/π)∫[dotH R − H R(dotH H+H dotH)R] ds.
Justified by compact path/gap and uniform integrable bounds from finite hop, R≤C/(λ+s²), second term C/(λ+s²)^2 with finite H, dotH continuous finite matrix. For the literal physical nearest-neighbor Wilson shift, dotH is sum over actual link direction z of finite-hop blocks dotH_z, support within fixed distance of that link and coefficient norm≤C||dot U_z|| (all spin matrices fixed, adjoint derivative bounded since U compact, backward derivative actual adjoint, AP phase constant). Differentiate H² literally dotH_z H+H dotH_z; retain actual incident stencil and same link owner. Thus linearity permits separate dotP_z per link, dotP=sum_z dotP_z, with exact bound
  ||(dotP_z)_xy||≤ C exp[-a(d(x,z)+d(y,z))] ||dot U_z|| .
For first term dotH_z localized both endpoints near z, R bounds give decay toward y; x near z. In second term H R dotH_z H R (and H R H dotH_z R) use finite-hop H and exponential rows on both sides of localized block, fixed neighborhood sum and integrable powers. Uniform real path gap yields C,a independent of torus, no number of affected paths count. P itself has exponential rows from sign integral using H finite-hop and R weighted row, integral finite, identity block local. Define K_z=[dotP_z,P], then convolution with P at smaller rate gives equally
  ||(K_z)_xy||≤C exp[-a'(d(x,z)+d(y,z))]||dot U_z||.
Proof for dotP_z P: sum w exp[-a(d(x,z)+d(w,z))] exp[-a d(w,y)], split spare and triangle d(y,z)≤d(y,w)+d(w,z), same reverse product. Individual dotP_z selfadjoint because link variation is real tangent and actual H Hermitian, so K_z anti-Hermitian. Also individual dotP_z satisfies differentiated projection identity (take variation only z at fixed admissible gap neighborhood; finite gap open) and sum preserves exact dotP. Thus J_z(x,y) same pair formula with K_z, real antisymmetric and J=Σ_z J_z. Bound
 |J_z(x,y)|≤C exp[-a'(d(x,z)+d(y,z))] exp[-a' d(x,y)] ||dot U_z||,
after smaller rate. This retains exact link owner and both true endpoint labels, including repeated occurrence in ordered path. If dotU_z is one normalized actual chart direction, insert its actual bound t(1+distance)^p and pay polynomial by spare rate; no need iterate derivatives through all prior physical histories.

## 3 Convert pair divergence to actual nearest-neighbor test flux
Choose deterministic shortest oriented path from x to y in a fixed axis order for each unordered pair with deterministic reversal for the opposite order (shortest representative ties chosen once); send J_z(x,y) along this path from x to y. Divergence outgoing minus incoming gives J_z(x,y)(δ_x−δ_y), exactly Σ_y J_z(x,y) at x. Denote resulting current j_{z,ℓ} on oriented positive elementary edges with sign for reverse; j=sum_z j_z. Then
   dot q=div j,   dot ν_f=Σ_{ℓ=(u,u+μ)} Δ_μ f(u) j_ℓ.
Each edge on the path is at distance ≤d(x,z)+d(x,y) from z. Using spare rate and path length d(x,y), for fixed P and smaller a'':
   Σ_ℓ (1+d(ℓ,z))^P exp(a''d(ℓ,z)) |j_{z,ℓ}|≤C_P||dot U_z||.
This follows by summing two endpoint shells with the previous pair bound; actual torus shortest reps and finite AP-independent scalar paths. No growth in full volume. Integrated along the actual gapped path, q_1−q_0=div∫j, same local test identity with integrated link direction cost. On a true regular protected radial segment of original coefficient calculus, this can be applied only if the entire actual Wilson interpolation has verified gap; at fixed chart smallness that follows from actual cap, not from arbitrary endpoint admissibility. Hard/nontrivial rank components may lack such a path, no replacement by interpolated fit.

This yields exact finite physical local axial **density** transport through a real gapped variation, with a canonical two-site pair current and a chosen nearest-neighbor accounting current. It is not the original local physical fermion axial variation Noether current J_f; comparing those and taking actual continuum limit requires original source action/normalization/contacts. Nor does it prove phase-blind rank-changing pressure. No score.
