import XuGap.CenteredFields
import XuGap.ContactRecursion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Simultaneous support tests on centered and raw words

These tests apply pointwise on original nonzero gauge support,
without any change of the integration law.
-/

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)

structure Surviving (l : List (Test r.slots)) : Prop where
  even : Even l.length
  within : l.length ≤ slotCount r.geometry.n
  enough : modeCount r U ≤ l.length
  sees : seesModes r U l.get

def WordSupport (W : Ket r.slots) : Prop :=
  ∀ l, W (letters l) ≠ 0 → Surviving r U l

theorem support_by_tests (W : Ket r.slots) (h : SilentBelow (modeCount r U) W)
    (q : KillsRadical r U W) (t : ∀ a, parity a = -a → W a = 0) : WordSupport r U W := by
  intro l d
  have s : W (blade l.get) ≠ 0 := by rwa [← letters_blade,List.ofFn_get]
  refine ⟨?_,?_,le_of_not_gt (fun b => s (h _ b _)),must_detect r U q _ s⟩
  · rcases Nat.even_or_odd l.length with e|e
    · exact e
    exact (s (t _ (by rw [parity_blade,e.neg_one_pow,neg_one_smul]))).elim
  · refine le_of_not_gt fun a => s ?_
    have c := Fintype.card_congr (slotOrder r.geometry.n)
    rw [Fintype.card_fin] at c
    rw [blade_excess (by exact c.trans_lt a),map_zero]

theorem support_phase (W : Ket r.slots) (h : WordSupport r U W) : WordSupport r U (W.comp tilt) := by
  intro l t
  apply h
  intro d
  apply t
  have p : tilt (letters l) = (-Complex.I)^l.length • letters l := by
    have q := tilt_blade l.get
    rwa [← letters_blade,List.ofFn_get] at q
  rw [LinearMap.comp_apply,p,map_smul,d,smul_zero]

variable (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem below_original : SilentBelow (modeCount r U) (original U) := by
  intro k t f
  rw [original,field_read]
  exact (physical_leading r U ha).1 k t (orderRows f)

theorem support_original : WordSupport r U (original U) :=
  support_by_tests r U _ (below_original r U ha) (kills_original r U ha) (fun _ => original_odd U)

theorem support_centered_field : WordSupport r U (centeredField U) := by
  apply support_by_tests r U
  · exact (direct_leading _).silence (below_original r U ha)
  · intro z hz a
    rw [centeredField,times,LinearMap.comp_apply,contact_shear.contract,
      kills_original r U ha z hz]
  · intro a pa
    apply original_odd U
    rw [← contact_shear.parity_action,pa,map_neg]

theorem support_bare : WordSupport r U (bareSource U) :=
  support_phase r U _ (support_original r U ha)

theorem support_centered : WordSupport r U (centeredSource U) := by
  rw [centered_phase]
  exact support_phase r U _ (support_centered_field r U ha)

#print axioms XuGap.OriginalMeasure.Occupied.support_by_tests
#print axioms XuGap.OriginalMeasure.Occupied.support_phase
#print axioms XuGap.OriginalMeasure.Occupied.below_original
#print axioms XuGap.OriginalMeasure.Occupied.support_original
#print axioms XuGap.OriginalMeasure.Occupied.support_centered_field
#print axioms XuGap.OriginalMeasure.Occupied.support_bare
#print axioms XuGap.OriginalMeasure.Occupied.support_centered

end XuGap.OriginalMeasure.Occupied
