# Fixed-unit scalar calibration of the physical free descended relative-jet edge: ν=1

This supplies the remaining *free* scalar of the heat-kernel edge comparison, with the same pinned native/LLC field and charge units already used for the conditional weak tree and elementary curvature Q1 columns. It does not prove actual normalized marked ternary homotopy; it is an exact free source calculation. Use parent note twist-comparison-physical-free-descended-edge-exact-heat-kernel-v2-dec29.md.

Primary physical Charges blob3748d6370edb846beba2f360eb611057151418b2 eqs.(1),(3),(4): raw free <X(u)X(0)^T>=−κ_X slash(u) C^-1/s²=(κ_X/2) slash(∂) C^-1 s^-1, s=|u|², κ_X=1/π²; potential κ_V=1/π². Raw opposite free flux Qbar_i^0 F_{μν}=c2[∂_μ(γ_ν X)_dot i−∂_ν(γ_μ X)_dot i], c2=−4π²κ_V=−4, and {Q_-^0,Qbar_i^0}=c0 d_i^native, c0=16. Existing pinned independent frame and normalization benchmark blob37c14858fe822be588ceb002fb2cffb6d21a86d5 §§2–4: C=diag(−J,J), γk blocks (0,−iσk;iσk,0), γ4 blocks (0,I;I,0), L=diag(1,−1), D=iσ1, t^μ=γμ C^-1, p_i^native=t^μ_{+dot i}∂μ. Raw F++=(1/2)Σ Fμν(γμγνC^-1)++; q_native phase removed =s_J Q_-^0, s_J=√a_Q/4. Fixed LLC-unit qhat=q_native/Qstar, Qstar=−4 s_Jρ_X/ρ_F; Fraw=ρ_F f_LLC, Xraw dotted spin carried by D/ρ_X into LLC, ρ_F=2 in the declared canonical gauge field. LLC b=f++/4, physical barλ=p c/2. No separately retuned spinor normalization.

## 1. Exact native two-point coefficient

Let v be a commuting four-component derivative placeholder and
  A(v)=Σ_{μν} v_μ (γμγνC^-1)_{++} γν.
The antisymmetrized derivative in Qbar F cancels the 1/2 in F++, because (C^-1)_{++}=0 and the off-diagonal Clifford products anticommute. The two-point output therefore is c2κ_X/2 times the dot,dot block of A(v) slash(v) C^-1 applied to s^-1. Exact four-variable symbolic Clifford matrix multiplication gives
  [A(v) slash(v) C^-1]_{dot i,dot α}=−2 p_i(v) p_α(v).
The accompanying standalone checker verifies all Clifford and C identities, exact polynomial identity coefficientwise, native-to-LLC matrices, and every scalar normalization below. Therefore
  <Qbar_i^0 Fraw++(x),Xraw_dot α(y)>=(−c2 κ_X) p_i p_α s^-1
  = (4/π²) p_i p_α s^-1.
The fields occur in exactly this order. Reverse orientation has the minus from original Ring Lemma4(11). The derivative identity determines the actual free covariance at arbitrary separated x,y, not only a shell moment.

## 2. Restore physical opposite charge and Dolbeault coordinate

The spin-frame L has L_+=1 and L_−=−1. Thus p_i^LLC=D_{ij}p_j^native and d_i^LLC=−D_{ij}d_j^native. With the already fixed qhat=s_J Q_-^0/Qstar, choose the actual comparison-unit opposite charge
  Qopp_i=−Qstar/(16 s_J) D_{ij} Qbar_j^0.
This is not a new fitted charge: its anticommutator with qhat is exactly −D d^native=d^LLC. For free letters b=Fraw++/(4ρ_F), p_α c=2 D_{αβ} Xraw_dotβ/ρ_X, the scalar of <Qopp_i b,p_α c> in the LLC physical derivative convention is
  κ_edge=(−Qstar/(16s_J)) (1/(4ρ_F)) (2/ρ_X) (4/π²)
        =−Qstar/(8s_Jρ_Fρ_Xπ²)
        =1/(2ρ_F²π²)
        =1/(8π²) for ρ_F=2.
All dependence on s_J and spinor phase/amplitude ρ_X cancels. Both D transformations appear, one on each dotted output, giving exactly p_i^LLC p_α^LLC. The charge sign is the anticommutator sign, not fitted by the desired kernel.

The primary LLC coordinate derivatives are D_i=∂/∂x^{+dot i}=−p_i^LLC/2, D^-_i=∂/∂x^{-dot i}=−d_i^LLC/2. The Dolbeault descendant ℓ_i=−Qopp_i/2 obeys {qhat,ℓ_i}=D^-_i. Hence the coordinate factor cancels against the first physical derivative in the free covariance and
  Σ_i d^-_i <ℓ_i b(x),p_α c(y)>=κ_edge Σ_i d^-_i D_i p_α^LLC s^-1
  =p_α^LLC [P_{0,∞}(u)]_Ω,
because the primary P has coefficient 1/(8π²). Exact ν=8π²κ_edge=1 in the declared common units. If another q or spinor frame is chosen, carry its charge scaling and both derivative transformations; do not retain ν without those conversions.

Applying the same relative heat convolution e^{-εH}−e^{-LH}, H=−Δ/2, gives exact p_α[P_{ε,L}]_Ω and cut p_α([K_ε]_Ω−[K_L]_Ω) free distribution. Derivatives on further input jets commute, and all c have ≥1 derivative, so no c0-dependent reconstruction. For the n=0 formal marked triangle, this now fixes both the literal free physical edge and its chosen heat-cut partner with no unknown scalar in this common frame. Still need actual same-history geometric ternary heat-mark realization, free-pair transfer, UV/IR joint profile control and actual weak marked bilinear comparison; the numeric formal 15/4 or NP prefactor is not thereby an actual physical result. No new score or ξ claim.
