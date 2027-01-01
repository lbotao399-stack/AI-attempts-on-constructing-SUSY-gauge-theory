import TargetEnclosingTest.Unit

/-! Uniform estimates use smooth dependence on the whole list of centers. Derivatives are in the last variable with the centers held fixed. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def Joint (G : (J → E4) → Tst) : Prop :=
  ContDiff ℝ ∞ (fun z : (J → E4) × E4 => G z.1 z.2)

variable {G L : (J → E4) → Tst}

theorem Joint.add (g : Joint G) (l : Joint L) : Joint (fun x => G x + L x) := by
  unfold Joint at *
  exact g.add l

theorem Joint.sub (g : Joint G) (l : Joint L) : Joint (fun x => G x - L x) := by
  unfold Joint at *
  exact g.sub l

theorem Joint.times (z : ℂ) (g : Joint G) : Joint (fun x => z • G x) := by
  unfold Joint at *
  exact g.const_smul z

theorem Joint.derivative (g : Joint G) (i : I4) :
    Joint (fun x => d i (G x)) := by
  let f := fun z : (J → E4) × E4 => G z.1 z.2
  have h : ContDiff ℝ ∞ f := g
  have k : ContDiff ℝ ∞ (fun z => fderiv ℝ f z (0,e i)) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  unfold Joint
  suffices (fun z : (J → E4) × E4 => d i (G z.1) z.2) =
      (fun z => fderiv ℝ f z (0,e i)) by rw [this]; exact k
  funext z
  let L : E4 →L[ℝ] (J → E4) × E4 := ContinuousLinearMap.inr ℝ (J → E4) E4
  let insert : E4 → (J → E4) × E4 := fun y => (z.1,y)
  have b : HasFDerivAt insert L z.2 :=
    (hasFDerivAt_const z.1 z.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id z.2)
  have r := ((h.differentiable (by simp)) (insert z.2)).hasFDerivAt.comp z.2 b
  change fderiv ℝ (f ∘ insert) z.2 (e i) = fderiv ℝ f z (0,e i)
  rw [r.fderiv]
  rfl

theorem Joint.list (g : Joint G) (u : List I4) : Joint (fun x => jet u (G x)) := by
  induction u with
  | nil => exact g
  | cons i t ih => exact ih.derivative i

theorem joint_sum {F : I4 → (J → E4) → Tst} (g : ∀ i, Joint (F i)) :
    Joint (fun x => ∑ i, F i x) := by
  simp only [Fin.sum_univ_four]
  exact (((g 0).add (g 1)).add (g 2)).add (g 3)

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Joint
#print axioms TargetEnclosingTest.Joint.add
#print axioms TargetEnclosingTest.Joint.sub
#print axioms TargetEnclosingTest.Joint.times
#print axioms TargetEnclosingTest.Joint.derivative
#print axioms TargetEnclosingTest.Joint.list
#print axioms TargetEnclosingTest.joint_sum
