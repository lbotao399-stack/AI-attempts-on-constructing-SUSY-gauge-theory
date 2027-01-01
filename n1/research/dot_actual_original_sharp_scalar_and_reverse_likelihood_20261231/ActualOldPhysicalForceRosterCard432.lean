import ActualOldE2ForceIncidentSixRoster432
import ActualOldPhysicalForceCommonMarkEnvelope432

/-! Exact cardinal bound for literal physical E2 force
roster, not all plaquette choices times volume. Forward
4 directions ×3 colors ×2 spin ×≤6 actual p; backward
one additional genuine held color. Two original carriers
per true physical label. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldForwardForceRosterEquiv432(x:Site n):
    ActualOldPhysicalForwardForce432 x≃
      (Σν:Fin 4,Fin 3×Fin 2×{p:OldPlaquetteIndex n //
        p∈actualOldPhysicalDensityHitRoster (x,ν)}) where
  toFun f:=⟨f.val.1,f.val.2.1,f.val.2.2.1,⟨f.val.2.2.2,f.property⟩⟩
  invFun f:=⟨(f.1,f.2.1,f.2.2.1,f.2.2.2.val),f.2.2.2.property⟩
  left_inv f:=by cases f;rfl
  right_inv f:=by cases f;rfl

def actualOldBackwardForceRosterEquiv432(x:Site n):
    ActualOldPhysicalBackwardForce432 x≃
      (Σν:Fin 4,Fin 3×Fin 2×Fin 3×{p:OldPlaquetteIndex n //
        p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν)}) where
  toFun f:=⟨f.val.1,f.val.2.1,f.val.2.2.1,f.val.2.2.2.1,
    ⟨f.val.2.2.2.2,f.property⟩⟩
  invFun f:=⟨(f.1,f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.val),f.2.2.2.2.property⟩
  left_inv f:=by cases f;rfl
  right_inv f:=by cases f;rfl

theorem actualOldForwardForceRosterCard432(x:Site n):
    Fintype.card (ActualOldPhysicalForwardForce432 x)≤144:=by
  classical
  rw [Fintype.card_congr (actualOldForwardForceRosterEquiv432 x),Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  calc
    _≤∑ν:Fin 4,3*2*6:=
      Finset.sum_le_sum fun ν _=>by
        have h:=actualOldIncidentFace_card_le432 (x,ν)
        omega
    _=_:=by norm_num

theorem actualOldBackwardForceRosterCard432(x:Site n):
    Fintype.card (ActualOldPhysicalBackwardForce432 x)≤432:=by
  classical
  rw [Fintype.card_congr (actualOldBackwardForceRosterEquiv432 x),Fintype.card_sigma]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
  calc
    _≤∑ν:Fin 4,3*2*3*6:=
      Finset.sum_le_sum fun ν _=>by
        have h:=actualOldIncidentFace_card_le432 (retreat x ν,ν)
        omega
    _=_:=by norm_num

theorem actualOldPhysicalForceRosterCard432(x:Site n):
    Fintype.card (ActualOldPhysicalForceLabel432 x×Bool)≤1152:=by
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_bool]
  have hF:=actualOldForwardForceRosterCard432 x
  have hB:=actualOldBackwardForceRosterCard432 x
  omega

end
end XuGap.ActualMicroscopicRowsU01
