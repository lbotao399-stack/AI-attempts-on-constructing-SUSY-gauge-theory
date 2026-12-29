import XuGap.WardLinkFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Calculus along a link flow
-/

noncomputable section
open Filter
open scoped Topology
namespace XuGap.Measured

variable {Ω : Type} [TopologicalSpace Ω] {T : LinkFlow Ω} {x : Ω}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Ω → E}

theorem Along.plus (h : Along T f x) (k : Along T g x) :
    Along T (fun w => f w + g w) x := by
  apply along_of_field (h.1.add k.1) (h.2.1.add k.2.1)
  filter_upwards [h.2.2,k.2.2] with y p q
  exact p.add q

theorem Along.sub (h : Along T f x) (k : Along T g x) :
    Along T (fun w => f w - g w) x := by
  apply along_of_field (h.1.sub k.1) (h.2.1.sub k.2.1)
  filter_upwards [h.2.2,k.2.2] with y p q
  exact p.sub q

theorem along_sum {J : Type} (s : Finset J) (p : J → Ω → E) (h : ∀ i, Along T (p i) x) :
    Along T (fun w => ∑ i ∈ s, p i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact along_const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).plus ih

theorem Along.comp (h : Along T f x) {G : E → F} (k : ContDiffAt ℝ 1 G (f x)) :
    Along T (fun w => G (f w)) x := by
  have d := (k.fderiv_right (m := 0) (by simp)).continuousAt
  have he : Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    ((contDiff_fst (𝕜 := ℝ) (n := 1)).clm_apply contDiff_snd).continuous
  apply along_of_field (d := fun y => fderiv ℝ G (f y) (velocity T f y))
    (k.continuousAt.comp h.1) (he.continuousAt.comp ((d.comp h.1).prodMk h.2.1))
  filter_upwards [h.2.2, h.1.eventually (k.eventually (by simp))] with y hy hG
  have b : DifferentiableAt ℝ G (f (T.move 0 y)) := by
    rw [T.zero]
    exact hG.differentiableAt le_rfl
  have a := b.hasFDerivAt.comp_hasDerivAt 0 hy
  simpa only [T.zero,Function.comp_def] using a

variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] {u v : Ω → A}

theorem Along.times (h : Along T u x) (k : Along T v x) :
    Along T (fun w => u w * v w) x := by
  apply along_of_field (h.1.mul k.1) ((h.2.1.mul k.1).add (h.1.mul k.2.1))
  filter_upwards [h.2.2,k.2.2] with y p q
  simpa only [T.zero] using p.mul q

theorem along_prod {J : Type} {B : Type} [NormedCommRing B] [NormedAlgebra ℝ B]
    (s : Finset J) (p : J → Ω → B) (h : ∀ i, Along T (p i) x) :
    Along T (fun w => ∏ i ∈ s, p i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact along_const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).times ih

#print axioms XuGap.Measured.Along.plus
#print axioms XuGap.Measured.Along.sub
#print axioms XuGap.Measured.along_sum
#print axioms XuGap.Measured.Along.comp
#print axioms XuGap.Measured.Along.times
#print axioms XuGap.Measured.along_prod

end XuGap.Measured
