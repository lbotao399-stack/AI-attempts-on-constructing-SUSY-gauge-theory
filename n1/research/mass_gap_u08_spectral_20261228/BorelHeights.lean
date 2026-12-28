import XuGap.ActiveSpectrum
import XuGap.FiniteSweep

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Borel selection of the greatest distinct eigenvalue below a moving cutoff

A real auxiliary variable witnesses the strict upper inequality.
The lower test includes equality. No spectral gap or rank is fixed.
-/

variable {I : Type} [Fintype I] [DecidableEq I]

def rootSystem (a : ℝ) (z : Entries I × ℝ) (y : ℝ × ℝ) : Prop :=
  a ≤ y.1 ∧ y.1 ≤ z.2 ∧ (z.2-y.1)*y.2 = 1 ∧
  (blockOf z.1 - (y.1:ℂ) • 1).det = 0

theorem closed_root_test (a : ℝ) :
    IsClosed {t : (Entries I × ℝ) × ℝ × ℝ | rootSystem a t.1 t.2} := by
  let T := (Entries I × ℝ) × ℝ × ℝ
  have g : Continuous (fun t : T => blockOf t.1.1) := continuous_block.comp continuous_fst.fst
  have b : Continuous (fun t : T => t.1.2) := continuous_fst.snd
  have x : Continuous (fun t : T => t.2.1) := continuous_snd.fst
  have y : Continuous (fun t : T => t.2.2) := continuous_snd.snd
  have d : Continuous (fun t : T => (blockOf t.1.1 - (t.2.1:ℂ) • 1).det) :=
    (g.sub ((Complex.continuous_ofReal.comp x).smul continuous_const)).matrix_det
  exact (isClosed_le continuous_const x).inter ((isClosed_le x b).inter
    ((isClosed_eq ((b.sub x).mul y) continuous_const).inter (isClosed_eq d continuous_const)))

theorem measurable_root_test (a : ℝ) :
    MeasurableSet {z : Entries I × ℝ |
      ∃ s : ℝ, a ≤ s ∧ s < z.2 ∧ (blockOf z.1 - (s:ℂ) • 1).det = 0} := by
  have e : {z : Entries I × ℝ | ∃ s : ℝ, a ≤ s ∧ s < z.2 ∧
      (blockOf z.1 - (s:ℂ) • 1).det = 0} =
      {z : Entries I × ℝ | ∃ y, rootSystem a z y} := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨s,h,t,d⟩
      exact ⟨(s,(z.2-s)⁻¹),h,t.le,mul_inv_cancel₀ (sub_ne_zero.mpr t.ne'),d⟩
    · rintro ⟨⟨s,u⟩,h,t,r,d⟩
      refine ⟨s,h,lt_of_le_of_ne t ?_,d⟩
      intro e
      change (z.2-s)*u = 1 at r
      rw [e,sub_self,zero_mul] at r
      exact zero_ne_one r
  rw [e]
  exact closed_witness (P := rootSystem a) (closed_root_test a)

variable (r : XuGap.ActualU1FiniteRegulator)

theorem lastBelow_measurable {b : r.gaugeConfig → ℝ} (hb : Measurable b) :
    Measurable (fun U => lastBelow (heights r U) (b U)) := by
  apply measurable_of_Ici
  intro a
  by_cases h : 0 < a
  · let T := fun U => (entriesOf (gramExtension r U),b U)
    let C := {z : Entries r.slots × ℝ |
      ∃ s : ℝ, a ≤ s ∧ s < z.2 ∧ (blockOf z.1 - (s:ℂ) • 1).det = 0}
    have e : (fun U => lastBelow (heights r U) (b U)) ⁻¹' Set.Ici a =
        {U | gaugeDensity r.beta U ≠ 0} ∩ T ⁻¹' C := by
      apply Set.ext
      intro U
      rw [Set.mem_preimage,Set.mem_Ici,lastBelow_test _ _ h]
      constructor
      · rintro ⟨s,d,p,q⟩
        obtain ⟨ha,t⟩ := (heights_det r s).mp d
        exact ⟨ha,s,p,q,t⟩
      · rintro ⟨ha,s,p,q,t⟩
        exact ⟨s,(heights_det r s).mpr ⟨ha,t⟩,p,q⟩
    have m : Measurable T :=
      (continuous_entries.comp (gram_extension_continuous r)).measurable.prodMk hb
    rw [e]
    exact (active_measurable r).inter (m (measurable_root_test a))
  · have e : (fun U => lastBelow (heights r U) (b U)) ⁻¹' Set.Ici a = Set.univ :=
      Set.eq_univ_of_forall fun U => (le_of_not_gt h).trans (lastBelow_nn _ _)
    rw [e]
    exact MeasurableSet.univ

#print axioms XuGap.OriginalMeasure.Occupied.closed_root_test
#print axioms XuGap.OriginalMeasure.Occupied.measurable_root_test
#print axioms XuGap.OriginalMeasure.Occupied.lastBelow_measurable

end XuGap.OriginalMeasure.Occupied
