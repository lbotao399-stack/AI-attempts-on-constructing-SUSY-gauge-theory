import ChargeLimit.GLTorus

/-! Actual second derivatives of noncommuting link paths, before taking the Wilson trace. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)
variable {α δ x y X Y J K : ℂ}
open NormedSpace (exp)
variable {A B C D F G : Two} {f g : ℂ → Two}

structure Second (f : ℂ → Two) (A B C : Two) : Prop where
  regular : Differentiable ℂ f
  at_zero : f 0 = A
  first : deriv f 0 = B
  second : HasDerivAt (deriv f) C 0

lemma Second.hd (h : Second f A B C) : HasDerivAt f B 0 :=
  h.first ▸ (h.regular 0).hasDerivAt

lemma Second.mul (h : Second f A B C) (k : Second g D F G) :
    Second (fun t => f t * g t) (A*D) (B*D + A*F) (C*D+B*F+(B*F+A*G)) := by
  have he : deriv (fun t => f t * g t) =
      fun t => deriv f t * g t + f t * deriv g t := by
    funext t
    exact ((h.regular t).hasDerivAt.fun_mul (k.regular t).hasDerivAt).deriv
  refine ⟨h.regular.mul k.regular,by rw [h.at_zero,k.at_zero],?_,?_⟩
  · simp only [he,h.first,k.first,h.at_zero,k.at_zero]
  rw [he]
  have ht := (h.second.fun_mul k.hd).add (h.hd.fun_mul k.second)
  rw [h.first,k.first,h.at_zero,k.at_zero] at ht
  exact ht

def tangent (A : Two) (t : ℂ) := exp (t • A)

lemma tangent_path (A : Two) : Second (tangent A) 1 A (A*A) := by
  have hd (t : ℂ) : HasDerivAt (tangent A) (tangent A t * A) t :=
    hasDerivAt_exp_smul_const A t
  have hz : tangent A 0 = 1 := by simp [tangent]
  have he : deriv (tangent A) = fun t => tangent A t * A := funext fun t => (hd t).deriv
  refine ⟨fun t => (hd t).differentiableAt,hz,by simp only [he,hz,one_mul],?_⟩
  rw [he]
  simpa only [hz,one_mul] using (hd 0).mul_const A

end ChargeLimit.VectorLoop
