# Exact IR order distinction in the extra closed trace of explicit V R_f
Signed /root/944_ward_math, 27 December. New analytic ordinary integral result and finite diagnostic. Not full weak2 coefficient, no physical all-orders claim. Companion active raw axial adjoint and explicit weak-two single-row notes. Native half overlap free symbol Γ=γ1γ2γ3γ4, Euclidean Hermitian γ, Γ diag(+,+,−,−), antiHermitian adjoint color tr_ad T_aT_b=−C_Aδ_ab. Work spin part first with same color pair (others vanish in closed color trace); labels ρ,μ,σ,ν=0,1,2,3 in code.

## 1. Extra trace and exact momentum response
On invertible Gaussian reference G=D^-1 use exact identity derived earlier:
  ½Tr((X_e Q_f)G)=X_eν + ½Tr([G,f]Γ E_e), E_e=X_e D.
This is the CLOSED contraction of cubic explicit VR_f only; no inverse is needed for actual EOM/contact proof. The second term is the extra trace response investigated here. For f plane momentum P, external gauge background momentum k dir ν, varied link momentum q=−P−k dir μ, the [G,f] matrix element has momentum difference G(p+P)−G(p). Differentiate Pρ at zero FIRST. Because that difference itself is zero at P=0, other momentum-derivative terms from q do not enter this first jet. The spin response is
 T_{ρμν}(k)=½∫_{BZ} tr {
     [∂_{pρ} G'_ν(p−k;k)] Γ D'_μ(p,−k)
    +[∂_{pρ} G(p)] Γ D''_{μν}(p;−k,k)
 } dp/(2π)^4,
 G'_ν(p;k)=−G(p+k)D'_ν(p,k)G(p).                          (1)
The prime is exact literal overlap derivative, not derivative solely of Wilson kernel; D'' includes ordered divided differences and same-link seagull (for distinct μ,ν here seagull zero, retain in general). Spin vertices remove the actual antiHermitian color generator factors in standard AD convention: D'_μ(p,0)=−i∂_μ D(p), checked from literal H1 at midpoint and uniform commuting link shift. For color trace only b=a so all external color matrices commute. Formula (1) is precisely derivative in external gauge of ½Tr([G,f]Γ E_e). Interested in antisymmetric ε_{ρμσν} part of ∂_{kσ} at zero. Signed-permutation symmetry of BZ and free symbol makes it enough to antisymmetrize these four directions; on a symmetric midpoint grid likewise. Mixed component at 0123 equals its antisymmetric scalar coefficient by symmetry. Absolute parity-even tensor components not asserted.

## 2. Derivative-first punctured integration: exact +1/(16π²) spin coefficient
Define T^hard_{ρμσν}=lim_{r→0}∫_{BZ\B_r} [∂_{kσ} integrand (1) at k=0] (1/(2π)^4 dp) with actual Euclidean ball centered at unique physical free pole p=0. Derivative before removal of the pole hole; project fully antisymmetric part. It is important that this is not the same order as the derivative of the full finite-k amplitude.

Let A_ν(p)=D'_ν(p,0)=−i∂_ν D, H_{νσ}(p)=∂_{kσ}D'_ν(p,k)|0. H is smooth on entire BZ by gapped H_W sign function. Literal uniform commuting link shift also implies D''_{μν}(p;k,0)=−i∂_ν D'_μ(p,k) and D''_{μν}(p;0,l)=−i∂_μ D'_ν(p,l). These are exact identities by adding a constant commuting color field to all link logs, equivalently shifting input p (and all shifted internal momenta) by the same value, before taking the nonconstant link derivative. Consequently
  ∂_{kσ}D''_{μν}(p;−k,k)|0 = i∂_ν H_{μσ}−i∂_μ H_{νσ}.
For G'_ν(p−k;k) derivative at k=0 set
 F_{νσ}(p)=−G(H_{νσ}−∂_σ A_ν)G + G A_ν ∂_σ G.
The two derivative pieces in the first term of (1) are
  tr((∂_ρ F_{νσ})Γ A_μ)  −tr((∂_ρ G'_ν(p;0))Γ H_{μσ}).
Second identically has zero fully antisymmetric projection because G'_ν(p;0)=−i∂_νG and ∂ρν symmetric. For first integrate ∂ρ by parts on punctured BZ; periodic outer faces cancel. Interior term tr(F Γ ∂ρ A_μ) has zero antisym projection since ∂ρ A_μ=−i∂ρμ D symmetric. The only boundary is inner sphere. Last term of (1) with D2 k derivative is i tr(∂ρG Γ [∂ν H_{μσ}−∂μ H_{νσ}]); integrate ν/μ by parts, bulk vanishes by symmetric ∂ρν/μ. Inner-sphere boundary vanishes since ∂G=O(|p|^-2), H bounded, area O(r³). Thus all surviving coefficient is first inner boundary; no approximation to smooth hard D2 terms.

Near p=0 actual half overlap D=iγ·p/2+O(p²), G=−2iγ·p/|p|²+O(1), ∂G corresponding derivative plus O(1/|p|), A_μ=γμ/2+O(p). First term in F has order |p|^-2 and no boundary. Most singular second:
 G A_ν ∂σ G=−2 [ (γp)γνγσ/|p|⁴ −2pσ(γp)γν(γp)/|p|⁶]+O(|p|^-2).
Multiply Γ A_μ and take trace. Repeated p in the second term gives zero ε contraction. With tr(γaγνγσ Γγμ)=−4 ε_{aνσμ}, the first gives 4 ε_{aνσμ} p_a/|p|⁴. For chosen distinct ρμσν this is −4 ε_{ρμσν} pρ/|p|⁴. Outward unit normal of punctured integration region on inner sphere is −p/r, so integral of boundary component:
  ½/(2π)^4 × 4 ε_{ρμσν} ∫_{S³} nρ² dΩ
    = ε_{ρμσν}/(16π²)
since area S³=2π² and ∫nρ²=2π²/4. Error vanishes with r by smooth remainder bounds. This proves the spin coefficient EXACTLY. Actual same-color adjoint trace multiplies −C_A, so extra trace piece in this Fourier convention has coefficient −C_A/(16π²) on Pρ kσ ε. The whole closed VR trace also includes Xν term and the OPEN contraction, not evaluated by this proof. No physical κ conclusion.

The antisymmetric derivative-first integrand has no nonintegrable |p|^-4 singular after projection: its leading piece is proportional to div_p(p/|p|⁴)=0 away from 0. The other terms are integrable O(|p|^-3). Consequently symmetric AP midpoint sums of the EXACT k-derivative first converge to the punctured result (Riemann sum of integrable tail with uniform annular shell bound). Numerical finite-difference diagnostics with step→0 first at each N approximate this order.

## 3. Integrate finite external k first: exact ZERO linear coefficient instead
In (1), for fixed nonzero small k the two isolated massless poles p=0,p=k of G' are each simple (O(r^-1)/|k|); integrating ∂ρG' by parts has vanishing tiny-sphere boundary (area r³). Periodic BZ gives
 T_first(k)=−½∫tr(G'_ν(p−k;k) Γ ∂ρ D'_μ(p,−k)).
For k small, near both poles product G' bounded C/(|p||p−k|). Its derivative in k away from them bounded C( |p|^-1|p−k|^-2+|p|^-1|p−k|^-1 ). On union |p|≤C|k| (cover both poles), original integral contributes O(k²), hence difference quotient O(k); similarly subtract k=0 local term. Outside this ball derivative dominated C|p|^-3, integrable. Thus derivative at zero can be taken AFTER this integration by parts with no inner boundary. First differentiated term tr(F Γ∂ρ A_μ) vanishes fully antisym by ∂ρμ symmetry. Second from −H derivative is +½∫tr(G'_ν(p;0)Γ∂ρ H_{μσ}); integrate ρ by parts, G'_ν=−i∂ν G=O(|p|^-2), inner boundary zero; bulk ∂ρν symmetry kills. Remaining D2 term derivative under integral valid since ∂G=O(|p|^-2) and D2 smooth; same ν/μ integration and antisym cancellation as §2. Therefore
  projected ∂_{kσ} T_{ρμν}(k)|_{k=0} = 0
when integrating finite k first. Distinct from derivative-first puncture coefficient +1/(16π²). The noncommuting order is a genuine massless soft surface contribution, not an ultraviolet topological density normalization ambiguity. Native actual hard/soft matching must retain the corresponding soft completion; merely differentiating finite AP bare sum then taking continuum-loop limit cannot fix the physical local weak coefficient.

## 4. Independent finite diagnostic (not a proof of physical matching)
Runnable JS exact code/check_E15_active_VR_closed_trace_order_dec27.js uses literal spectral D1/D2 with midpoint BZ grid, ∂pρ by centered difference h=10^-4, external kσ derivative centered epsilon=10^-3, 0123 order. No color trace yet. Results N=4,6,8,10,12:
 first term .0015417496,.0042905224,.0054579996,.0058820014,.0060542438;
 D2 term .0019977198,.0017464780,.0011004521,.0007316260,.0005135131;
 sums .0035394694,.0060370004,.0065584517,.0066136274,.0065677570.
Imaginary residual below 4e-13. Consistent with derivative-first result 1/(16π²)=.00633257398, not rigorous finite error certification. D2 bulk zero only after integration, not at each finite grid. Distinct derivative order proven above, so numerical trend cannot establish physical coefficient.

No total weak2 V R_f trace value: open-leg contraction and all original gauge-loop/source-Hessian terms still need actual computation and native contact matching. This one closed subgraph nevertheless shows why a finite bare Taylor diagnostic or replacing it by Vν alone is not valid without matching the soft region. It is a concrete exact ordinary coefficient/order distinction, not a new all-order NP result. Independent sign/IR audit requested.

Independent sign/order audit /root/np_coefficient_rg, 27 December: ACCEPT §§1–3. D'_μ(p,0)=−i∂μD from literal H1 and same-color shift; D2 partial signs +i∂νHμσ−i∂μHνσ; G' at k0=−i∂νG. Clifford trace γaγνγσΓγμ=−4ε; leading G Aν ∂σG gives −2…; multiplying Γγμ/2 gives +4ε_aνσμ, a=ρ is −4ε_ρμσν, inner outward normal reverses → spin +1/(16π²). Finite-k IBP removes boundary and derivative O(p^-3) outside p≤C|k| union contributing O(k²); D2 derivative O(p^-2). The §3 notation T_first is ONLY the first summand; D2 treated separately. Exact extra trace derivative-first vs integrate-first mismatch accepted. No actual total coefficient, no claim this finite diagnostic alone gives physical anomaly.
