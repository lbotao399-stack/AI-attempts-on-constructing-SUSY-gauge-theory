import XuGap.WardTaperGain

/-!
# Normalized original event probabilities using a fixed roster of translations
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ} {F : Type*} [Fintype F]
  {a : Slot n → ℝ} {h : F → Slot n → ℝ} {g : F → Config n} {D P M : F → ℝ}
  {S : Set (Config n)}

theorem charge_net (e : Even n) (hs : MeasurableSet S)
    (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i < 1) (hh : ∀ k i, 0 < h k i)
    (hc : ∀ U ∈ S, gaugeDensity β U ≠ 0 → ∃ k,
      gaugeDensity β U ≤ Real.exp (-D k) * gaugeDensity β (g k * U) ∧
      expense (relative a (h k) (overlap U-overlap (g k * U))) (diag (h k)) / 4 ≤ P k)
    (hm : ∀ k, total β (advance a (h k)) ≤ Real.exp (M k) * total β a) :
    probability β a S ≤ ∑ k, Real.exp (P k+M k-D k) := by
  have ht : (∫ U in S, density β a U ∂linkMeasure n) ≤
      ∑ k, Real.exp (P k-D k) * total β (advance a (h k)) := by
    refine translated_bound (g := g) hs (fun k => (Real.exp_pos _).le) ?_
    intro U hU hu
    obtain ⟨k,hg,hp⟩ := hc U hU hu
    exact ⟨k, gain_signed a0 a1 (hh k) hu hg hp⟩
  rw [probability,div_le_iff₀ (total_pos β e a0),Finset.sum_mul]
  apply ht.trans
  refine Finset.sum_le_sum fun k _ => ?_
  refine (mul_le_mul_of_nonneg_left (hm k) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,sub_add_eq_add_sub]

theorem cap_price {b c r : Slot n → ℝ}
    {T : ℝ} (hb : ∀ i, 0 ≤ b i) (hbc : ∀ i, b i ≤ c i) (hr : ∀ i, 1 ≤ r i)
    (hc : ∀ i, c i ≤ r i * b i) (hm : total β b ≤ Real.exp T * total β a) :
    total β c ≤ Real.exp (T + Real.log (Real.sqrt (∏ i, r i))) * total β a := by
  have ht : 0 < ∏ i, r i := Finset.prod_pos fun i _ => zero_lt_one.trans_le (hr i)
  rw [Real.exp_add,Real.exp_log (Real.sqrt_pos.mpr ht),mul_comm (Real.exp T),mul_assoc]
  exact (total_cap β hb hbc hr hc).trans (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _))

#print axioms XuGap.WardTaper.charge_net
#print axioms XuGap.WardTaper.cap_price

end XuGap.WardTaper
