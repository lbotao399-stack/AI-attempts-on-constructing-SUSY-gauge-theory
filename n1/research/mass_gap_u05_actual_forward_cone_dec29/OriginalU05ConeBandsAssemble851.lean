import XuGap.OriginalU05ConeEnergyBand851
import Mathlib.Data.Real.Archimedean
open Filter MeasureTheory Set
namespace XuGap.NativeSchwartz
theorem originalU05ConeBandsAssemble851 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E p : X → ℝ)
    (hEm : Measurable E) (hE : ∀ᵐ x ∂μ, 0 ≤ E x)
    (hzero : ∀ᵐ x ∂μ.restrict {x | E x = 0}, p x = 0)
    (hband : ∀ a b : ℚ, 0 < a → a ≤ b →
      ∀ᵐ x ∂μ.restrict {x | E x ∈ Icc (a:ℝ) (b:ℝ)}, |p x| ≤ (b:ℝ)) :
    ∀ᵐ x ∂μ, |p x| ≤ E x := by
  classical
  have hz : ∀ᵐ x ∂μ, E x = 0 → p x = 0 :=
    (ae_restrict_iff' (measurableSet_eq_fun hEm measurable_const)).mp hzero
  have hB : ∀ a b : ℚ, ∀ᵐ x ∂μ, 0 < a → a ≤ b →
      E x ∈ Icc (a:ℝ) (b:ℝ) → |p x| ≤ (b:ℝ) := by
    intro a b
    by_cases ha : 0 < a
    · by_cases hab : a ≤ b
      · have hs : MeasurableSet {x | E x ∈ Icc (a:ℝ) (b:ℝ)} := hEm measurableSet_Icc
        filter_upwards [(ae_restrict_iff' hs).mp (hband a b ha hab)] with x hx _ _
        exact hx
      · exact Eventually.of_forall fun x h₁ h₂ => (hab h₂).elim
    · exact Eventually.of_forall fun x h₁ => (ha h₁).elim
  filter_upwards [hE,hz,ae_all_iff.mpr (fun a => ae_all_iff.mpr (hB a))] with x hx hxz hxb
  by_cases h : E x=0
  · simp [hxz h,h]
  · have hp : 0 < E x := lt_of_le_of_ne hx (Ne.symm h)
    by_contra! hbad
    obtain ⟨a,ha₀,haE⟩ := exists_rat_btwn hp
    obtain ⟨b,hEb,hbp⟩ := exists_rat_btwn hbad
    have ha : 0 < a := by exact_mod_cast ha₀
    have hab : a ≤ b := by exact_mod_cast (show (a:ℝ) ≤ (b:ℝ) from haE.le.trans hEb.le)
    exact not_lt_of_ge (hxb a b ha hab ⟨haE.le,hEb.le⟩) hbp
#print axioms originalU05ConeBandsAssemble851
end XuGap.NativeSchwartz
