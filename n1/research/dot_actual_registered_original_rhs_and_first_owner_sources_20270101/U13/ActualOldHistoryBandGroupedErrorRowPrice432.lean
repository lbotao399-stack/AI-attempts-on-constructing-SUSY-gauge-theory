import ActualOldHistoryBandTransportRowPrice432

/-! Direct actual cumulative grouped error per true two-path
label and intermediate spin. Endpoint unique, complete cap
applied before color resolution; literal Fourier products.
No per-path gauge sample or signed row replacement. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)(cut:Paper.Lattice N)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
variable (η K:ℝ)(hη:0<η)(hK:0<K)

theorem actualOldHistoryBandErrorRowOnePath432
    (i:SpinSite N)(p:ActualOccupiedTwoBandPaths×Fin 4)(c d:Fin 3)(C D:ℝ)(hC:0≤C)(hD:0≤D)
    (hF:‖actualOldHistoryBandFourier432 hs p.1.1.1 i.2 p.2‖≤C)
    (hG:∀β,‖actualOldHistoryBandFourier432 hs p.1.2.1 p.2 β‖≤D)
    (hAP:‖actualOccupiedPaperAP cut i.1 (actualBandJoinedRoute p.1)‖=1):
    (∑j:SpinSite N,‖(actualOldHistoryBandErrorBank432 hs U cut η K r stride a).coeff i j p c d‖*
      (actualOldHistoryBandErrorBank432 hs U cut η K r stride a).weight i j p)≤
      4*((C*D/(24:ℝ)^2)*(2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2))*
        Real.exp (a*stride*((actualBandJoinedRoute p.1).length+(actualBandComparisonRoute p.1).length)):=by
  classical
  let dest:=actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)
  let δ:=2*K*η*(1+(actualBandJoinedRoute p.1).length:ℝ)^2
  let w:=Real.exp (a*stride*((actualBandJoinedRoute p.1).length+(actualBandComparisonRoute p.1).length))
  have hCap:=actualOldHistoryBandCappedEntryBound432 U i.1 η K hη hK p.1 c d
  have hδ:0≤δ:=by dsimp [δ];positivity
  calc
    _≤∑j:SpinSite N,if j.1=dest then (C*D/(24:ℝ)^2)*δ*w else 0:=by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj:j.1=dest
      · have h1:actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)=j.1:=hj.symm
        simp only [actualOldHistoryBandErrorBank432,actualOldHistoryBandErrorCoeff432,h1,if_true,
          Matrix.smul_apply,smul_eq_mul,norm_mul,norm_div,norm_pow,Complex.norm_ofNat,hAP,mul_one]
        rw [if_pos hj]
        have hFD:‖actualOldHistoryBandFourier432 hs p.1.1.1 i.2 p.2‖*
            ‖actualOldHistoryBandFourier432 hs p.1.2.1 p.2 j.2‖≤C*D:=
          mul_le_mul hF (hG j.2) (norm_nonneg _) hC
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (div_le_div_of_nonneg_right hFD (by positivity))
            (by simpa [δ] using hCap) (norm_nonneg _) (by positivity))
          (Real.exp_nonneg _)
      · have h1:actualOccupiedPaperRouteEnd i.1 (actualBandJoinedRoute p.1)≠j.1:=by
          simpa [dest,ne_comm] using hj
        simp [actualOldHistoryBandErrorBank432,actualOldHistoryBandErrorCoeff432,h1,hj]
    _=_:=by
      rw [Fintype.sum_prod_type]
      simp [δ,w,dest,mul_assoc]

/-- The exact optical factor 24² is solely from the two
ordered path averages; this algebra sums over all original
numbered order pairs and intermediate spin, not distinct
resulting path words. -/
theorem actualOldHistoryBandDoubleOrdersScalar432(C D δ w:ℝ):
    (∑ao:Equiv.Perm (Fin 4),∑bo:Equiv.Perm (Fin 4),∑s:Fin 4,
      4*(C*D/(24:ℝ)^2*δ)*w)=16*C*D*δ*w:=by
  have h: Fintype.card (Equiv.Perm (Fin 4))=24:=by decide
  simp [h]
  ring

end Step17Source.Occupied.Marked
