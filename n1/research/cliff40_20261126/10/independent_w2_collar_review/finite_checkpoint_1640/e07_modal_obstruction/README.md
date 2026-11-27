# Adjacent native β8 BB: center-twirl identity and all-spin obstruction

Fixed original β8 N6 AP Wilson–Majorana, finite a=2κ in [1/5,3/10], original coherent source map and actual native spatial clover. Use e07_adjacent_native_trace's K,V,R5,H and physical ordinary trace. No simultaneous gauge path or Gibbs model changes.

## Exact plaquette grading, with true Z cancellation
For every spatial link e the operation C_e: U_e→−U_e acts unitarily on gauge L², preserves the physical gauge sector, and commutes with K (simultaneous center change at both endpoints of its kernel). The native adjoint hopping/spatial Fock matrices are unchanged. Only v_W changes: 4 plaquettes touch one spatial link and their single action changes have absolute value ≤2, giving ratio in [e^-64,e^64] at β8. This scalar local bound does not compare products of V,K,V in the Loewner order. Virtual conjugation H↦C H C† has exactly unchanged Z=Tr(HK), not a distinct sampled law.

Split the lower magnetic annihilator into l=Σ_{P} l_P, one oriented plaquette P per physical square, grouping its four based clover leaves attached to their actual four Fock positions. The link-center group acts by C l_P C† = χ_P(C) l_P. Distinct P use distinct link sets (N_s=6), so their characters are orthogonal. Define actual normalized source Gram
  M_{PQ}=Tr_phys(H l_P† K l_Q)/Z,  Z=Tr_phys(HK).
M is positive semidefinite. Exact original adjacent row is (1/216)·1†M1. The average over center conjugations of **the source** at fixed H is (1/216)·Tr M; equivalently average over conjugating H at fixed source, keeping the exact same Z. This is only a distinct observable. A trace/diagonal lower cannot control 1†M1 in general (basic PSD matrix with +1 diagonal and −1 off diagonal already kills uniform direction). A sufficient sharp evidence ledger could prove 1†M1>216e−158 directly, or give a diagonal lower D and verify 2Σ_{P<Q} Re M_{PQ}>216e−158−D with real oriented phases retained. Individual fixed-center flip weights, plaquette marginals, or spatial rotation alone do not evaluate this off-diagonal source interference. H includes the non-center-invariant physical v_W each time, so `Tr M` cannot be silently presented as the original answer.

## No state-independent rescue by summing all actual source rows
Let H_0 be the compact physical spatial gauge-link space times finite Fock. Its scalar K kernel is everywhere strictly positive with finite upper bound M_K and positive lower m_K, before restricting to invariant functions (Fock identity). Use normalized gauge-invariant nonnegative bump φ_δ supported on any continuous spatial-clover small neighborhood, e.g. all plane clovers norm <δ (nonempty open containing identity). Set x_δ(U)=φ_δ(U)|0>, physical constant Fock vacuum in the fiber. This family exists for every δ>0 and is not an introduced sampling law.

Let W_k be the **true** native hopping magnetic source coefficient for any of the four spin rows. Lower rows have W_k=l_k V/sqrt(a); upper rows use W_k=V l_k†/sqrt(a) up to fixed basis coefficients (order dictated by source theorem). Every row obeys ||W_k(U)|| ≤ C δ on this support by exact linearity of spatial clover, CAR, and bounded full vF, irrespective of pairing. Thus
  Σ_k <W_k x_δ, K W_k x_δ> ≤ 4 M_K C² δ² (∫φ_δ)^2.
By K positive as an operator and acting as Fock identity, the denominator can keep only the vacuum Fock component of Vx_δ. That component is φ_δ(U)<0|V(U)|0> ≥v_min φ_δ(U), v_min>0 on compact physical regulator, so
  <V x_δ,K V x_δ> ≥ m_K v_min² (∫φ_δ)^2.
The ratio tends to zero. Thus no constant c>0 can make Σ_k W_k† K W_k ≥ c V K V as a universal physical form. This is a genuine original-regulator obstruction, not a claim the actual R5 thermal state concentrates near flat fields; that weighting is exactly the missing extra input. In particular even summing spin and preserving upper/lower source ordering cannot turn the normalized trace into a uniform CAR lower.

No adjacent normalized target or ABS denominator sign is verified. Both center-twirl identity and flat-bump obstruction preserve physical Gauss and AP thermal definition; no gauge sampling, fermion solve or Git.
