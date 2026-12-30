import XuGap.WardTaperNet

/-!
# The full event test with per-link changes and no deleted kernel tail
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ} {F E : Type*} [Fintype F] [Fintype E]
  {a : Slot n → ℝ} {h : F → Slot n → ℝ} {g : F → Config n} {D M C : F → ℝ}
  {S : Set (Config n)} {J : F → Slot n → E → ℝ} {d : F → E → ℝ}

theorem link_net (e : Even n) (hs : MeasurableSet S)
    (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1)
    (hh : ∀ k i, 0 < h k i) (h1 : ∀ k i, h k i ≤ 1)
    (hj : ∀ k i e, 0 ≤ J k i e) (hc : ∀ k i j, ∑ e, J k i e * J k j e ≤ C k)
    (hn : ∀ U ∈ S, gaugeDensity β U ≠ 0 → ∃ k,
      gaugeDensity β U ≤ Real.exp (-D k) * gaugeDensity β (g k * U) ∧
      ∀ i j, ‖(overlap U-overlap (g k * U)) i j‖ ≤ ∑ e, J k i e * J k j e * d k e)
    (hm : ∀ k, total β (advance a (h k)) ≤ Real.exp (M k) * total β a) :
    probability β a S ≤ ∑ k, Real.exp (kernelCost a (h k) (J k) (d k) (C k)+M k-D k) := by
  refine charge_net (g := g) e hs a0 a1 hh ?_ hm
  intro U hU hu
  obtain ⟨k,hg,hx⟩ := hn U hU hu
  refine ⟨k,hg,?_⟩
  have he := quadratic (relative a (h k) (overlap U-overlap (g k * U))) (diag (h k))
    (right_energy _ (fun i => by rw [abs_of_pos (hh k i)]; exact h1 k i))
  rw [diag_energy] at he
  exact div_le_div_of_nonneg_right (he.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (weighted_relative (hj k) (hc k) hx (a1) (hh k)) (by norm_num : (0:ℝ) ≤ 3)) _)) (by norm_num)

#print axioms XuGap.WardTaper.link_net

end XuGap.WardTaper
