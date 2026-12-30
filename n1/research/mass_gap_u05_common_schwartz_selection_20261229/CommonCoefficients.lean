import XuGap.CommonFieldsInput
import XuGap.CommonTerms
import XuGap.ActualU1FiniteWellDefined

/-!
# Continuous coefficients of the actual clover and spin words

This includes all iterated differences at fixed cutoff with the
original adjoint links, orientations and antiperiodic spin shift.
-/

noncomputable section
open LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1GaugeContinuityU01
open scoped Matrix Matrix.L2OpNorm
namespace XuGap.CommonOS

variable {n : ℕ} [NeZero n]

theorem spin_path (ds : List (Fin 4)) :
    Continuous (fun U : Config n => spinDiffs U ds) := by
  induction ds with
  | nil => exact continuous_const
  | cons μ ds h =>
    change Continuous (fun U : Config n => wilsonDiff U μ * spinDiffs U ds)
    unfold wilsonDiff
    exact (continuous_const.smul
      ((shift_continuous μ).sub (shift_continuous μ).matrix_conjTranspose)).mul h

theorem color_path (ds : List (Fin 4)) (ρ σ : Fin 4) (x : Site n) (a : Fin 3) :
    Continuous (fun U : Config n =>
      ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ)) x a) := by
  induction ds generalizing x a with
  | nil =>
    simp only [List.foldr_nil,curvatureCoord]
    exact Complex.continuous_ofReal.comp (continuous_const.mul
      (traceReal_continuous.comp (continuous_const.mul (actual_clover_continuous x ρ σ))))
  | cons μ ds h =>
    simp only [List.foldr_cons,colorDiff]
    apply continuous_const.mul
    apply Continuous.sub
    · apply continuous_finset_sum
      intro b _
      exact (Complex.continuous_ofReal.comp
        ((adjColor_continuous a b).comp (continuous_apply (x,μ)))).mul (h _ _)
    · apply continuous_finset_sum
      intro b _
      exact (Complex.continuous_ofReal.comp
        ((adjColor_continuous b a).comp (continuous_apply (retreat x μ,μ)))).mul (h _ _)

theorem factor_expansion (x : Site n) (p : Factor) :
    Expansion (fun U : Config n => factorAt U x p) := by
  rcases p with ⟨⟨ds,ρ,σ⟩|⟨ds,α⟩,a⟩
  · simp only [factorAt,Algebra.algebraMap_eq_smul_one]
    exact Expansion.piece _ (color_path ds ρ σ x a) _
  · simp only [factorAt,row]
    apply Expansion.sum Finset.univ (fun i U => spinDiffs U ds (x,α,a) i • FreeAlgebra.ι ℂ i)
    intro i
    exact Expansion.piece _ ((continuous_apply i).comp
      ((continuous_apply (x,α,a)).comp (spin_path ds))) _

theorem poly_expansion (a : ℝ) (x : Site n) (v : Raw) :
    Expansion (fun U : Config n => polyAt a U x v) := by
  induction v using FreeAlgebra.induction with
  | grade0 z =>
    simp only [AlgHom.commutes]
    exact Expansion.const _
  | grade1 p =>
    simp only [polyAt,FreeAlgebra.lift_ι_apply]
    exact (factor_expansion x p).scale _
  | mul _ _ ih jh =>
    simp only [map_mul]
    exact ih.times jh
  | add _ _ ih jh =>
    simp only [map_add]
    exact ih.plus jh

#print axioms XuGap.CommonOS.spin_path
#print axioms XuGap.CommonOS.color_path
#print axioms XuGap.CommonOS.factor_expansion
#print axioms XuGap.CommonOS.poly_expansion

end XuGap.CommonOS
