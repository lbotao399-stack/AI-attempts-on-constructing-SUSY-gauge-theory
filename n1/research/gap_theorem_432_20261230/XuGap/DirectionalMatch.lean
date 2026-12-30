import XuGap.PointSelection
import XuGap.WilsonWord

/-!
# Matching the ray and Euclidean coefficients

The shared Wilson hypothesis identifies the finite local sums on
a spatial ray. No equality of the two remainders, of their derivatives
or of separated non-spatial Hilbert-space words is used.
-/

open Filter

noncomputable section

namespace XuGap

variable {I A V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {P : Separated I V}
  (F : FinitePart) (j : V →ₗ[ℂ] H)

def AngularWord.localSum (W : AngularWord P A) (a : A) (t : ℝ) : V :=
  ∑ k, W.c k t • W.field a k

theorem AngularWord.local_value (W : AngularWord P A) (a : A) :
    F.HasValue (fun t => j (W.localSum a t)) (j (W.part F a)) := by
  simp only [AngularWord.localSum, AngularWord.part, map_sum, map_smul]
  exact F.expansion Finset.univ W.c (fun k => j (W.field a k))

theorem FinitePart.sum {ι : Type*} (s : Finset ι) (x : ι → ℝ → H) (v : ι → H)
    (h : ∀ i, F.HasValue (x i) (v i)) :
    F.HasValue (fun t => ∑ i ∈ s, x i t) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using F.constant (0 : H)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end XuGap
