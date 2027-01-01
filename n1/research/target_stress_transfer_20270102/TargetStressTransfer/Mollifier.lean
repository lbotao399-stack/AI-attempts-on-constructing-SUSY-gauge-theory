import TargetStressTransfer.RealCharge

/-! Use one shrinking real-time mollifier on both orders. Translation derivatives converge in operator norm at a fixed outer energy. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {κ : ℝ → GoT.Test}
local notation "Field" => Module.End ℂ U.smooth
def width (n : ℕ) := 1 / ((n : ℝ) + 1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width;positivity

theorem width_le (n : ℕ) : width n ≤ 1 := by
  unfold width
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  linarith [(Nat.cast_nonneg (α := ℝ) n)]

def approx (f : GoT.Test) (n : ℕ) := unitAt f (width_pos n)

theorem point_limit (sp : U.SpectrumIn forwardCone) {E : ℝ} {A : Op} (h : supported U E A)
    {f : GoT.Test} (m : mass f = 1) :
    Tendsto (fun n => average U A (approx f n)) atTop (𝓝 A) := by
  let G : Fin 4 → ℝ → Op := fun μ _ => changeBy (momentum U E μ) A
  have t : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have z := t.mul_const (4 * moment f * height G E)
  rw [zero_mul] at z
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    displacement U sp h (height_nonneg G E) (fun μ => le_height G μ E) m (width_pos n)) z

theorem derivative_limit (sp : U.SpectrumIn forwardCone) {E : ℝ} {A : Op} (h : supported U E A)
    {f : GoT.Test} (m : mass f = 1) (μ : Fin 4) :
    Tendsto (fun n => average U A (diff μ (approx f n))) atTop
      (𝓝 ((-phase μ) • changeBy (momentum U E μ) A)) := by
  have t := point_limit U sp h m
  have c : Tendsto (fun n => changeBy (momentum U E μ) (average U A (approx f n))) atTop
      (𝓝 (changeBy (momentum U E μ) A)) :=
    (tendsto_const_nhds.mul t).sub (t.mul tendsto_const_nhds)
  apply (c.const_smul (-phase μ)).congr'
  filter_upwards with n
  rw [neg_smul,ibp U sp h,neg_neg]

end
end TargetStressTransfer

#print axioms TargetStressTransfer.width
#print axioms TargetStressTransfer.width_pos
#print axioms TargetStressTransfer.width_le
#print axioms TargetStressTransfer.approx
#print axioms TargetStressTransfer.point_limit
#print axioms TargetStressTransfer.derivative_limit
