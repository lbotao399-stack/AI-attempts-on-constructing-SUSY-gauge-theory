import ActualOldHistoryFreeEndEndpointGeometry432
import ActualOldHistoryPhysicalAPColorPrice432

/-! Literal physical free Ep/Eh one-path weighted price.
Original fixed-current-stage analytic alias/Fourier bound is
the one scalar input; AP/adjoint and true canonical lift
length are actual native geometry, not independent row caps.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)

theorem actualOldFreeEndCenteredResidueBound432 (x:SpinSite N)(j:Fin 4):
    (actualCellCentered s.L (actualFineCellIndex s.L s.positive x).1 j).natAbs≤s.L/2:=by
  unfold actualCellCentered
  have hr:((actualFineCellIndex s.L s.positive x).1 j).val<s.L:=
    ((actualFineCellIndex s.L s.positive x).1 j).isLt
  omega

theorem actualOldFreeEndCanonicalLengthBound432(x:SpinSite N)(d:LiftVector)(particle:Bool):
    (canonicalRoute (actualFreeEndLift s.L s.positive x d particle)).length≤
      s.L*(∑j:Fin 4,(d j).natAbs)+2*s.L:=by
  rw [canonicalRoute_length]
  calc
    _≤∑j:Fin 4,s.L*(d j).natAbs+s.L/2:=by
      apply Finset.sum_le_sum
      intro j _
      unfold actualFreeEndLift
      apply Int.natAbs_add_le.trans
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
      have hsign:(if particle then (1:ℤ) else -1).natAbs=1:=by cases particle<;>norm_num
      rw [hsign,one_mul]
      exact Nat.add_le_add_left (actualOldFreeEndCenteredResidueBound432 s x j) _
    _≤_:=by
      simp [Finset.sum_add_distrib,Finset.mul_sum]
      omega

variable (U:Paper.GaugeField N)(cut:Paper.Lattice N)(r:(Paper.Lattice N×Fin 4)→List Read)
variable (a:ℝ)(ha:0≤a)(F:LiftVector→ℝ)
variable (hF:∀d,0≤F d)
variable (hEp:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellEp432 hs s) d i j‖≤F d)
variable (hEh:∀d i j,‖actualFreeEndFourier (actualOldHistoryCellEh432 hs s) d i j‖≤F d)
local notation "Ep"=>actualOldHistoryFreeParticleEndBank432 (M:=M) hs s U cut r a
local notation "Eh"=>actualOldHistoryFreeHoleEndBank432 (M:=M) hs s U cut r a

def actualOldFreeEndWeightedScalarPrice432(d:LiftVector):ℝ:=
  F d*Real.exp(a*(s.L:ℝ)*((∑j:Fin 4,(d j).natAbs:ℕ)+2))

theorem actualOldHistoryFreeEpWeightedPathPrice432
    (i:SpinSite M)(j:SpinSite N)(d:LiftVector)(c e:Fin 3):
    ‖(Ep).coeff i j d c e‖*(Ep).weight i j d≤
      if actualOldParticleEndpointOK432 s.L s.positive i.1 j.1 d then
        actualOldFreeEndWeightedScalarPrice432 s a F d
      else 0:=by
  unfold actualOldParticleEndpointOK432 actualOldFreeEndWeightedScalarPrice432
  by_cases h:actualOccupiedPaperRouteEnd (actualSmoothRoot s.L i.1)
    (canonicalRoute (actualFreeEndLift s.L s.positive j d true))=j.1
  · simp only [actualOldHistoryFreeParticleEndBank432,actualFreeEndLift,actualFineCellIndex,
      h,if_true,Matrix.smul_apply,smul_eq_mul,norm_mul]
    have hAP:=actualOldHistoryPaperAPNorm432 cut (actualSmoothRoot s.L i.1)
      (canonicalRoute (actualFreeEndLift s.L s.positive j d true))
    have hAd:=actualOldHistoryPaperTransportEntryNorm432 U (actualSmoothRoot s.L i.1)
      (canonicalRoute (actualFreeEndLift s.L s.positive j d true)) c e
    rw [hAP,mul_one]
    apply mul_le_mul
    · exact (mul_le_of_le_one_right (norm_nonneg _) hAd).trans (hEp _ _ _)
    · apply Real.exp_le_exp.mpr
      have hlen:=actualOldFreeEndCanonicalLengthBound432 s j d true
      exact_mod_cast (mul_le_mul_of_nonneg_left (by exact_mod_cast hlen:((canonicalRoute
        (actualFreeEndLift s.L s.positive j d true)).length:ℝ)≤
        s.L*((∑q:Fin 4,(d q).natAbs:ℕ)+2)) ha)
    · positivity
    · exact hF d
  · simp [actualOldHistoryFreeParticleEndBank432,actualFreeEndLift,actualFineCellIndex,h]

theorem actualOldHistoryFreeEhWeightedPathPrice432
    (i:SpinSite N)(j:SpinSite M)(d:LiftVector)(c e:Fin 3):
    ‖(Eh).coeff i j d c e‖*(Eh).weight i j d≤
      if actualOldHoleEndpointOK432 s.L s.positive i.1 j.1 d then
        actualOldFreeEndWeightedScalarPrice432 s a F d
      else 0:=by
  unfold actualOldHoleEndpointOK432 actualOldFreeEndWeightedScalarPrice432
  by_cases h:actualOccupiedPaperRouteEnd i.1
    (canonicalRoute (actualFreeEndLift s.L s.positive i d false))=actualSmoothRoot s.L j.1
  · simp only [actualOldHistoryFreeHoleEndBank432,actualFreeEndLift,actualFineCellIndex,
      h,if_true,Matrix.smul_apply,smul_eq_mul,norm_mul]
    have hAP:=actualOldHistoryPaperAPNorm432 cut i.1
      (canonicalRoute (actualFreeEndLift s.L s.positive i d false))
    have hAd:=actualOldHistoryPaperTransportEntryNorm432 U i.1
      (canonicalRoute (actualFreeEndLift s.L s.positive i d false)) c e
    rw [hAP,mul_one]
    apply mul_le_mul
    · exact (mul_le_of_le_one_right (norm_nonneg _) hAd).trans (hEh _ _ _)
    · apply Real.exp_le_exp.mpr
      have hlen:=actualOldFreeEndCanonicalLengthBound432 s i d false
      exact_mod_cast (mul_le_mul_of_nonneg_left (by exact_mod_cast hlen:((canonicalRoute
        (actualFreeEndLift s.L s.positive i d false)).length:ℝ)≤
        s.L*((∑q:Fin 4,(d q).natAbs:ℕ)+2)) ha)
    · positivity
    · exact hF d
  · simp [actualOldHistoryFreeHoleEndBank432,actualFreeEndLift,actualFineCellIndex,h]

end
end Step17Source.Occupied.Marked
