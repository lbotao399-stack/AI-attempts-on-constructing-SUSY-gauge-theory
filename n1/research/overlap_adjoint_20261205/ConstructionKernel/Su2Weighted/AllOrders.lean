import Su2Weighted.Cauchy

/-! Every nonempty word of invariant derivatives. The innermost Cauchy integral uses a single-link difference, while the remaining circles stay inside one common link ball. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

def price (a : ℝ) (L : List (Mark n)) : ℝ := (L.map (fun d => 2 * ‖d.2‖ / a)).prod

def loss (R : ℝ) (L : List (Mark n)) := price (R / (L.length+1 : ℝ)) L

theorem price_cons (a : ℝ) (d : Mark n) (L : List (Mark n)) :
    price a (d::L) = (2*‖d.2‖/a) * price a L := rfl

theorem loss_eq (R : ℝ) (L : List (Mark n)) :
    loss R L = (2*(L.length+1:ℝ)/R)^L.length * (L.map (fun d => ‖d.2‖)).prod := by
  have he (a : ℝ) (J : List (Mark n)) :
      price a J = (2/a)^J.length * (J.map (fun d => ‖d.2‖)).prod := by
    induction J with
    | nil => simp [price]
    | cons d J ih =>
      rw [price_cons,ih,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
      ring
  rw [loss,he,div_div_eq_mul_div]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Config n} {F : Links n → E} {R a K : ℝ}

theorem ordered_bound (hr : R ≤ 1) (ha : 0 < a) (hk : 0 ≤ K)
    (hf : ∀ Z, ‖Z-actual U‖ ≤ R → AnalyticAt ℂ F Z)
    (hv : ∀ e W Z, Except e W Z → ‖W-actual U‖ ≤ R → ‖Z-actual U‖ ≤ R →
      ‖F W - F Z‖ ≤ K*‖W-Z‖)
    (L : List (Mark n)) (hl : L ≠ []) (Z : Links n) (hz : ‖Z-actual U‖ + L.length*a ≤ R) :
    ‖jet L F Z‖ ≤ K * price a L := by
  induction L generalizing Z with
  | nil => exact (hl rfl).elim
  | cons d L ih =>
    rw [List.length_cons,Nat.cast_succ] at hz
    have hn : 0 ≤ (L.length:ℝ)*a := by positivity
    have h₀ : ‖Z-actual U‖ ≤ R := by linarith
    have h₁ (W : Links n) (hw : ‖W-Z‖ ≤ a) : ‖W-actual U‖ + L.length*a ≤ R := by
      linarith [norm_sub_le_norm_sub_add_norm_sub W Z (actual U)]
    have h₂ (W : Links n) (hw : ‖W-Z‖ ≤ a) : ‖W-actual U‖ ≤ R := by linarith [h₁ W hw]
    rw [jet,price_cons,mul_left_comm K,← mul_assoc,mul_comm _ K,mul_right_comm]
    by_cases hs : L = []
    · subst L
      change ‖fderiv ℂ F Z (direction d Z)‖ ≤ K * 1 * (2 * ‖d.2‖ / a)
      rw [mul_one]
      apply cauchy d ha (link_small U (h₀.trans hr)) (F Z)
      intro W he hw
      exact ⟨hf _ (h₂ W hw),(hv d.1 W Z he (h₂ W hw) h₀).trans
        (mul_le_of_le_one_right hk (by linarith [norm_nonneg (Z-actual U)]))⟩
    apply cauchy d ha (link_small U (h₀.trans hr)) 0
    intro W _ hw
    rw [sub_zero]
    exact ⟨analytic_jet (hf _ (h₂ W hw)) _,ih hs W (h₁ W hw)⟩

theorem at_center (hr : 0 < R) (hu : R ≤ 1) (hk : 0 ≤ K)
    (hf : ∀ Z, ‖Z-actual U‖ ≤ R → AnalyticAt ℂ F Z)
    (hv : ∀ e W Z, Except e W Z → ‖W-actual U‖ ≤ R → ‖Z-actual U‖ ≤ R →
      ‖F W - F Z‖ ≤ K*‖W-Z‖)
    (L : List (Mark n)) (hl : L ≠ []) :
    ‖jet L F (actual U)‖ ≤ K * loss R L := by
  apply ordered_bound hu (by positivity : 0 < R / (L.length+1 : ℝ)) hk hf hv L hl
  rw [sub_self,norm_zero,zero_add,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end XuGap.Su2Construction.Weighted
end
