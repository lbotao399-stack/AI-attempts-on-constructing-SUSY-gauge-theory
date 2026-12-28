import XuGap.LeadingDegree

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Zero-mode detection on every centered test, even above saturation

An unseen mode kills a coefficient without dividing by the vacuum.
The same obstruction survives both exterior contact transports.
-/

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

def KillsRadical (V : Ket r.slots) : Prop :=
  ∀ z : r.slots → ℂ, r.actualD U *ᵥ z = 0 → ∀ a, V (remove z a) = 0

theorem kills_original (ha : gaugeDensity r.beta U ≠ 0) : KillsRadical r U (original U) := by
  intro z hz a
  have q : majoranaMatrix U masslessTuning *ᵥ z = 0 := by
    rw [majoranaMatrix,← Matrix.mulVec_mulVec]
    change charge *ᵥ (r.actualD U *ᵥ z) = 0
    rw [hz,Matrix.mulVec_zero]
  have t : z ᵥ* majoranaMatrix U masslessTuning = 0 := by
    have s := massless_transpose ha
    rw [majoranaMatrix,massive_zero,← neg_eq_zero,← Matrix.vecMul_neg,← s,
      Matrix.vecMul_transpose]
    rwa [majoranaMatrix,massive_zero] at q
  rw [original,← field_contract ha,t,map_zero,LinearMap.zero_apply,map_zero]

theorem kills_bare (ha : gaugeDensity r.beta U ≠ 0) : KillsRadical r U (bareSource U) := by
  intro z hz a
  rw [bareSource,LinearMap.comp_apply,tilt_remove,map_smul,kills_original r U ha z hz,smul_zero]

theorem kills_centered (ha : gaugeDensity r.beta U ≠ 0) : KillsRadical r U (centeredSource U) := by
  intro z hz a
  rw [centeredSource,times,LinearMap.comp_apply,auxiliary_shear.contract,kills_bare r U ha z hz]

theorem must_detect {V : Ket r.slots} (h : KillsRadical r U V) {k : ℕ} (f : Fin k → r.slots → ℂ)
    (t : V (blade f) ≠ 0) : seesModes r U f := by
  intro z hz q
  funext i
  have d := h z hz (raw (unitRow i) (blade f))
  rw [remove_raw,remove_disjoint z f q,map_zero,sub_zero,map_smul,smul_eq_mul,
    unitRow,dotProduct_single_one] at d
  exact (mul_eq_zero.mp d).resolve_right t

theorem necessary_centered (ha : gaugeDensity r.beta U ≠ 0) {k : ℕ} (f : Fin k → r.slots → ℂ)
    (t : centeredSource U (blade f) ≠ 0) : modeCount r U ≤ k ∧ seesModes r U f :=
  ⟨le_of_not_gt (fun d => t (below_centered r U ha _ d f)),
   must_detect r U (kills_centered r U ha) _ t⟩

#print axioms XuGap.OriginalMeasure.Occupied.kills_original
#print axioms XuGap.OriginalMeasure.Occupied.kills_bare
#print axioms XuGap.OriginalMeasure.Occupied.kills_centered
#print axioms XuGap.OriginalMeasure.Occupied.must_detect
#print axioms XuGap.OriginalMeasure.Occupied.necessary_centered

end XuGap.OriginalMeasure.Occupied
