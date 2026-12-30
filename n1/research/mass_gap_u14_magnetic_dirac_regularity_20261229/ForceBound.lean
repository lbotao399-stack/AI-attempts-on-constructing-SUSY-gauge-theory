import Regularity.WeightedTerms
import Regularity.UniformField

/-!
# Separate the connection term from the two cutoff errors
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

theorem real_smul_sq (r : ℝ) (v : Fiber) : ‖r • v‖^2 = r^2*‖v‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem triangle_sq (u v : Fiber) : ‖u+v‖^2 ≤ 2*‖u‖^2 + 2*‖v‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2).trans ?_
  nlinarith [sq_nonneg (‖u‖-‖v‖)]

theorem scaled_force (v : Trial)
    (t : ‖(imageD a v).val x‖^2 ≤ C * radSq a x * ‖v.val x‖^2 ∨ maskFn a z x = 0)
    (N : ℕ) :
    force a z N v x ≤ 2*C*radSq a x*weightedMass a z N v x + boundaryTerm a z N v x := by
  rw [force,weightedMass,boundaryTerm,cut_image,cut_eval,smul_add]
  refine (triangle_sq _ _).trans ?_
  simp only [real_smul_sq]
  rcases t with t | t
  · have d := mul_le_mul_of_nonneg_left t
      (show 0 ≤ 2*(sampleWeight a z N x)^2 * (maskFn a z x)^2 by positivity)
    linarith only [d]
  rw [t]
  ring_nf
  exact le_rfl

theorem solution_force (k : boundedPotential C) (b : a ∈ box) (t : ε ∈ Set.Icc (-1:ℝ) 1)
    (p : Test u) (q : harmonic ε u) (z : ℝ) (N : ℕ) (x : Vec) :
    force a z N (trimmed a p) x ≤ 2*C*radSq a x*weightedMass a z N (trimmed a p) x +
      boundaryTerm a z N (trimmed a p) x := by
  apply scaled_force
  rcases le_total (radSq a x) 32 with d | d
  · exact .inl (uniform_image k b t p q d)
  exact .inr (window_end z d)

#print axioms XuGap.MagneticGrid.Regularity.real_smul_sq
#print axioms XuGap.MagneticGrid.Regularity.triangle_sq
#print axioms XuGap.MagneticGrid.Regularity.scaled_force
#print axioms XuGap.MagneticGrid.Regularity.solution_force

end XuGap.MagneticGrid.Regularity
