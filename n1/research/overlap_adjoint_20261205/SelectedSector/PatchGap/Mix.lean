import PhysicalWindows.Mixture
import PatchGap.Orthogonal

/-! Insert a physical color triplet once into the full channel sum. Every other channel contributes zero to this combination and remains in the Gram. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Sprint19 Matrix
variable [NeZero n] {I F : Type} [Fintype F] {R : ℕ}
    {a : F → Coordinate n} {x : Coordinate n} {W : Windows I (Coordinate n)}
    {V : Rows (Coordinate n) F} {Z : Link n → Matrix (Fin 3) (Fin 3) ℝ}
    {Q : ActualNativeAdditiveAxialCurl851.Cochain n → ℝ}
    {A D t : ℝ}

def weights (labels : Fin 3 ↪ F) (d : Fin 3 → ℝ) : F → ℝ :=
  Function.extend labels d (fun _ => 0)

theorem three (labels : Fin 3 ↪ F) (d : Fin 3 → ℝ)
    (hn : ∀ i, near R x (a (labels i)))
    (f : F → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) :
    (∑ j ∈ neighborhood R a x, f j (weights labels d j)) = ∑ i, f (labels i) (d i) := by
  have b : Finset.univ.map labels ⊆ neighborhood R a x := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact in_neighborhood.mpr (hn _)
  rw [← Finset.sum_subset b,Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg _ (labels.injective.extend_apply d _ i)
  intro j _ bad
  have k : ¬ ∃ i, labels i = j := fun ⟨i,h⟩ => bad (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,h⟩)
  simp only [weights,Function.extend,dif_neg k,hf]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.weights
#print axioms XuGap.PatchGap.three
