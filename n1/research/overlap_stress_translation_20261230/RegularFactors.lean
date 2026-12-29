import CompactTest
import StressClaim

/-!
# Recover regular compact factors from the profile predicate
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

def combine (t : ℝ) (y : Fin 3 → ℝ) : E4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (Fin.cons t y)

theorem combine_time (t : ℝ) (y : Fin 3 → ℝ) : combine t y 0 = t := rfl

theorem combine_space (t : ℝ) (y : Fin 3 → ℝ) : (fun k => combine t y k.succ) = y := by
  funext k
  change Fin.cons (α := fun _ : Fin 4 => ℝ) t y k.succ = y k
  rw [Fin.cons_succ]

theorem smooth_time (y : Fin 3 → ℝ) : ContDiff ℝ ∞ (fun t => combine t y) := by
  apply contDiff_euclidean.2
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [combine_time]; exact contDiff_id
  · simp only [show ∀ t, combine t y k.succ = y k from
      fun t => congrFun (combine_space t y) k]
    exact contDiff_const

theorem smooth_space (t : ℝ) : ContDiff ℝ ∞ (fun y => combine t y) := by
  apply contDiff_euclidean.2
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [combine_time]; exact contDiff_const
  · simp only [show ∀ y, combine t y k.succ = y k from
      fun y => congrFun (combine_space t y) k]
    exact contDiff_apply ℝ ℝ k

theorem time_positive {η : ℝ → ℝ} {τ : ℝ} (a : tsupport η ⊆ Set.Icc (-τ) τ)
    (nz : (∫ t, η t) = 1) : 0 < τ := by
  by_contra! bad
  have zero : η =ᵐ[MeasureTheory.volume] (fun _ => (0:ℝ)) := by
    have out : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [out] with t hn
    by_contra h
    have m := a (subset_closure (show t ∈ Function.support η from h))
    exact hn (by linarith [m.1,m.2])
  rw [MeasureTheory.integral_congr_ae zero] at nz
  simp at nz

#print axioms LocalStress.combine
#print axioms LocalStress.combine_time
#print axioms LocalStress.combine_space
#print axioms LocalStress.smooth_time
#print axioms LocalStress.smooth_space
#print axioms LocalStress.time_positive
end LocalStress
