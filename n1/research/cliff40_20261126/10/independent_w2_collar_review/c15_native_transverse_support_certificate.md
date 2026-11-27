# Native C15 transverse support certificate: retained scalar weight is not retained score

Use precisely the positive lifted native first-body and fixed mass/terminal left-angle conventions in c15_native_mixed_schur_score.md and the original class kernel in c15_native_terminal_haar_tracking.md. Any accepted mask f may depend on the retained U and full native tag and may be an exact projection, but it must be fixed in the two derivatives considered here; moving eligibility has its own contacts. No concrete Calendar-admitted f supplied.

Suppose R=|Q|>0. For each fixed fine U/tag, average f over rotations about Qhat to get f0, a positive mass-preserving zonal mask (for a measure-valued projection use the averaged measure). For c=cosθ,s=sinθ, t=z s R, define
  Z_f=∫f exp(t n·Qhat)dσ,  m_f=∫n f exp(t n·Qhat)dσ,
  m_perp=m_f−(m_f·Qhat)Qhat.
Then f0 preserves Z_f and m_f·Qhat **pointwise**, exactly, including any fine field/labels. For R=0 use any fixed axis for the averaging; the same bound below holds and the omitted term is −zs q0 a·m_perp. Thus f0 leaves all no-angle jets D,N,D_l,N_l unchanged, including the normalized marked value F=N/D and its mass derivative. The angle jet difference is precisely
  δJ=e^(zcq0)/Z(z) ·zs · a·[−q0 m_perp+(m_perp×Q)].
On the transverse plane the map −q0 I+(·×Q) has singular values sqrt(q0²+R²)=1, so
  |δJ| ≤ |zs| |a_perp| e^(zcq0)/Z(z) ||m_perp||.
With W=e^(zcq0)Z_f/Z(z) and γ=||m_perp||/Z_f (take γ=0 on W=0), this is |δJ/W|≤|zs| |a_perp|γ, γ∈[0,1]. The original axis and signs can be kept via δJ itself, or bounded as a certified harmonic residual.

Under μ_f normalized by true positive accepted body u_rest W, f and f0 have the same incoming history law. Put e=δJ/W and B=∂_l A, M=∂_l log Pf, both retaining the original mark/lift. Since the masks are frozen, ∂_l e=0 at fixed U/tag. Then exact output differences are
  δF = 0,
  δF_t = E[(A−EA)e],
  δF_lt = E[(B−EB+(A−EA)(M−EM)−Cov(A,M))e].
These include the original B score-contact and connected denominator. The formula is obtained by subtracting the native same-law expressions Cov(A,S) and Cov(B,S)+Cum(A,M,S) with only their terminal score changed. A usable conditional certificate is to integrate absolute coefficient envelopes against |zs||a_perp|γ with respect to μ_f, or use Cauchy products from the same law. If the resulting upper bound E_* is smaller than a proven absolute margin of the retained approximation, the exact result has the same sign; if approximation reports zero with nonzero discarded-harmonic bound, it is not a sign certificate. Coarser bounds are |δF_t|≤Δ_A|zs|E[γ|a_perp|], and |δF_lt|≤(Δ_B+2Δ_AΔ_M)|zs|E[γ|a_perp|].

## Positive lower denominator and scalar mismatch

For an absolutely continuous nonnegative selector with unweighted class acceptance α_f(U,tags)=∫f dσ≥α_min>0 pointwise, the physical positive lift bound uses K_e≥e^(−|z|)/Z(z) and the same other-edge floors. Thus D_f≥α_min D_floor, where D_floor is the already-pinned fixed-terminal uniform lower bound from c15_finite_native_body_producer.md (λ=0; at nonzero masses inside gap choose h'=h−|λ|, retain Wilson exponent and actual frozen z). More generally α_f may vanish: with all masks independent of parameter, D_f≥D_floor ∫ℓ_U(tags) α_f(U,tags) dHaar(U), because D_floor was a pointwise floor before likelihood and ℓ has total 1. A uniform floor or certified same-law positive mass, not pointwise >0 on a single Haar-null configuration, is needed. For normalized class delta projections replace α_f by their finite mass, and the same estimate holds; such delta conditioning does not certify Calendar admission.

If proposed approximation also truncates scalar/zonal support, the above δF=0 no longer holds. With unnormalized weight difference ΔW and approximation D_g,F_g known, exact F_f−F_g=E[u_rest(A−F_g)ΔW]/D_f. For the mixed quotient certify all eight raw-jet differences before substitution: each is a scalar integral of ΔW against its A/B/M factor or of ΔJ against that factor; plug simultaneous intervals into the exact raw numerator and divide by the independently positive D_f³. A scalar acceptance-only certificate never controls score jets when shape changes. If g has a moving mask, add derivative/contact terms separately rather than using these frozen-mask formulas.

## Sharp sign-control fixture

Use q=(3/5,0,0,4/5), V_±=(3/5,±4/5,0,0), T=(0,1,0,0), z=1; native score formula gives same W and transverse conditional scores ∓12/25, while zonal average has J=0, γ=1. The projected orientation saturates the operator norm bound with respect to T only up to q0=3/5; choosing T parallel to (−q0 m+m×Q) attains the exact transverse norm 1. Use an independent two-history exact algebra control with those conditional scores and distinct positive source inverse readings A,B for two diagonal profiles. In one history flip the mask from n=+x to −x, leaving the other history at a zonal projector. Reversing that one mask flips both F_t and F_lt with no change in D or F and exact zonal zeros. The verifier checks this separately from the norm fixture. It is a synthetic scalar/source regression after authentic single-link SU(2) factors, not a reported native full-law sign. No sampler, native eligibility rule, Git write or GPU action.
