import XuGap.OriginalU05LogFiniteExceptions851
open Set Filter Topology MeasureTheory
namespace XuGap.NativeSchwartz
theorem originalU05LogPrimitive851 (u v g : ℝ → ℝ) (A B : ℝ)
    (bad : Set ℝ) (hbad : bad.Finite)
    (hc : ContinuousOn v (Icc A B))
    (hd : ∀ x ∈ Icc A B, HasDerivAt u (v x) x)
    (heq : ∀ x ∈ Icc A B, x ∉ bad → v x = g x)
    (a b : ℝ) (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ B) :
    u b-u a = ∫ x in a..b, g x := by
  have hsub : Icc a b ⊆ Icc A B := Icc_subset_Icc ha hb
  have hder : ∀ x ∈ uIcc a b, HasDerivAt u (v x) x := by
    rw [uIcc_of_le hab]
    exact fun x hx => hd x (hsub hx)
  have hvi : IntervalIntegrable v volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.mono hsub
  have hgood : ∀ᵐ x : ℝ ∂volume, x ∉ bad := ae_iff.mpr (by simpa using hbad.measure_zero volume)
  have he : (∫ x in a..b, v x) = ∫ x in a..b, g x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hgood] with x hx hx'
    rw [uIoc_of_le hab] at hx'
    exact heq x (hsub ⟨hx'.1.le,hx'.2⟩) hx
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hder hvi).symm.trans he
#print axioms originalU05LogPrimitive851
end XuGap.NativeSchwartz
