import TargetThinVolume.Chessboard

/-! Limits are taken on each fixed torus. Shift invariance and reflection comparisons need only hold up to errors tending to zero. The errors can vary with the tiling and the wall. -/

namespace TargetThinVolume
noncomputable section
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
open scoped BigOperators
variable {H : ℕ} [NeZero H] {X : Type} {tag : X → Bool}
  {turn : Fin 4 → X → X} {x y : X}
variable {F : (Index → X) → ℝ} {κ : ℝ}
open Filter Topology
variable {G : ℕ → (Index → X) → ℝ}
def compatible (H : ℕ) (tag : X → Bool) (turn : Fin 4 → X → X)
    (G : ℕ → (Index → X) → ℝ) : Prop :=
  (∀ μ a, tag (turn μ a) = tag a) ∧
  ∀ a, Tiling H (kind tag) a →
    (∀ q : Index, Tendsto (fun n => G n (fun i => a (i+q)) - G n a) atTop (𝓝 0)) ∧
    ∀ μ, Tendsto (fun n =>
      max (G n a ^ 2 - G n (up H turn μ a) * G n (dn H turn μ a)) 0) atTop (𝓝 0)

omit [NeZero H] in
theorem reflects_of_limit (h : compatible H tag turn G)
    (p : ∀ n a, 0 ≤ G n a)
    (l : ∀ a, Tiling H (kind tag) a → Tendsto (fun n => G n a) atTop (𝓝 (F a))) :
    Reflects H (kind tag) turn F := by
  have k : ∀ μ t a, kind tag t a → kind tag t (turn μ a) :=
    fun μ _ a z => (h.1 μ a).trans z
  refine ⟨k,fun a z => ge_of_tendsto (l a z) (Eventually.of_forall (fun n => p n a)),
    fun a z q => ?_,fun a z μ => ?_⟩
  · exact sub_eq_zero.mp (tendsto_nhds_unique
      ((l _ (z.shift q)).sub (l a z)) ((h.2 a z).1 q))
  · have t := ((l a z).pow 2).sub ((l _ (z.up k μ)).mul (l _ (z.dn k μ)))
    exact sub_nonpos.mp (le_of_tendsto_of_tendsto t ((h.2 a z).2 μ)
      (Eventually.of_forall fun _ => le_max_left _ _))

end
end TargetThinVolume

#print axioms TargetThinVolume.compatible
#print axioms TargetThinVolume.reflects_of_limit
