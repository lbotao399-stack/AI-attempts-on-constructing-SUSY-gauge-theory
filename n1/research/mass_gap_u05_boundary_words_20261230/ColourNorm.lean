import BoundaryWords.Clover

/-! Successive covariant differences of the clover field. Both adjoint transports are kept in their original directions. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01
variable [NeZero n] {x y : Site n} {U : Config n} {a : ℝ}

theorem colour_sum {H : ℝ} (r : Fin 3 → ℂ) (v : Fin 3 → ℂ)
    (e : ∀ a, ‖r a‖ ≤ 1) (h : ∀ a, ‖v a‖ ≤ H) :
    ‖∑ a, r a * v a‖ ≤ 3 * H := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : Fin 3, H := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (e a)).trans (h a)
    _ = _ := by simp

theorem colour_step (U : Config n) (μ : Fin 4) (v : Site n → Fin 3 → ℂ)
    {H : ℝ} (h : ∀ x b, ‖v x b‖ ≤ H) (x : Site n) (a : Fin 3) :
    ‖colorDiff U μ v x a‖ ≤ 3 * H := by
  rw [colorDiff,norm_mul,show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans
  have f := colour_sum (fun b => (adjColor (U (x,μ)) a b:ℂ)) _ (adjoint_entry _ _) (h (advance x μ))
  have g := colour_sum (fun b => (adjColor (U (retreat x μ,μ)) b a:ℂ)) _
    (fun b => adjoint_entry _ b a) (h (retreat x μ))
  linarith

theorem colour_bound (U : Config n) (ρ σ : Fin 4) (ds : List (Fin 4)) (x : Site n) (a : Fin 3) :
    ‖ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ)) x a‖ ≤
      (3:ℝ)^ds.length * 2 := by
  induction ds generalizing x a with
  | nil => simpa using curvature_bound U x ρ σ a
  | cons μ ds ih =>
    apply (colour_step U μ _ ih x a).trans
    rw [List.length_cons,pow_succ]
    exact le_of_eq (by ring)

#print axioms BoundaryWords.colour_sum
#print axioms BoundaryWords.colour_step
#print axioms BoundaryWords.colour_bound

end BoundaryWords
end
