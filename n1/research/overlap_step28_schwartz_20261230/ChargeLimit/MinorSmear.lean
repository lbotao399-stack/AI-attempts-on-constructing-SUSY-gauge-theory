import ChargeLimit.MinorIntegral
import ChargeLimit.MinorLetters
import ChargeLimit.FastInitial

/-! No count of lattice sites enters the smearing bound. It works
on the whole joint Schwartz space in every arity. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

def majorant (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (l : Fin k → Paper.Field) :=
  loss N β c * total Z l

theorem majorant_nonneg (N : ℕ+) (β : ℝ) (hc : IsCutoff c)
    (Z : MatrixZ) (l : Fin k → Paper.Field) : 0 ≤ majorant N β c Z l :=
  mul_nonneg (zero_le_one.trans (one_le_loss N β hc)) (total_nonneg _ _)

theorem labels_bound (β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (x : Fin k → Lattice N) :
    ‖expectation β c (letters Z l x)‖ ≤ majorant N β c Z l :=
  expectation_bound hc (fun _ hu => words_cover hc hu Z l x)

open Cubes

lemma step_bound {a B K : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {f : 𝓢(Points k,ℂ)} (hf : Controls (degree k) 0 f K)
    {E : (Fin k → Lattice N) → ℂ} (hb : 0 ≤ B) (he : ∀ x, ‖E x‖ ≤ B) :
    ‖Cubes.sum a (fun x => f (sample a x) * E x)‖ ≤
      (3^degree k * K * B) * mass k := by
  rw [← step_integral ha]
  apply integral_le_mass
  intro y
  by_cases h : ∃ x : Fin k → Lattice N, y ∈ cell a (sample a x)
  · obtain ⟨x,hx⟩ := h
    have hd : dist y (sample a x) ≤ 2 := by linarith [cell_dist ha hx]
    have hl := hf.local_bound (by norm_num : (0:ℝ) ≤ 2) hd
    rw [step_value ha _ hx,norm_mul,← mul_assoc]
    rw [show (3:ℝ) = 1+2 by norm_num]
    exact mul_le_mul hl (he x) (norm_nonneg _) (by have := hf.nonneg; positivity)
  push Not at h
  have := hf.nonneg
  rw [step_zero a _ h,norm_zero,mul_zero]
  positivity

theorem correlation {a K : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (β : ℝ)
    (hc : IsCutoff c) (Z : MatrixZ) (l : Fin k → Paper.Field)
    {f : 𝓢(Points k,ℂ)} (hf : Controls (degree k) 0 f K) :
    ‖latticeCorrelation (N:=N) a β c Z l f‖ ≤
      (3^degree k * K * majorant N β c Z l) * mass k := by
  have he := step_bound ha ha' hf (majorant_nonneg N β hc Z l) (labels_bound β hc Z l)
  simp only [Cubes.sum,← mul_assoc] at he
  exact he

end ChargeLimit.Minor
