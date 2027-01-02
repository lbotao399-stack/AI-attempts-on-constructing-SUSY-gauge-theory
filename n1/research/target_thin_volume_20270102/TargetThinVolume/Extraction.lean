import TargetThinVolume.Torus

/-! The signed numerator divided by its own vacuum converges for the physical two-cell placement. The repeated filling bounds can be tested cofinally, with no simultaneous subsequence required. -/

namespace TargetThinVolume
noncomputable section
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
open scoped BigOperators
variable {H : ℕ} [NeZero H] {X : Type} {tag : X → Bool}
  {turn : Fin 4 → X → X} {x y : X}
variable {F : (Index → X) → ℝ} {κ : ℝ}
open Filter Topology
variable {G : ℕ → (Index → X) → ℝ}
variable {Z : ℕ → ℂ} {N : ℕ → (Index → X) → ℂ} {v : ℂ}
theorem extract_torus (q : torus κ v) (p : 0 ≤ κ) : ‖v‖ ≤ κ ^ 2 := by
  obtain ⟨H,hH,X,hX,tag,turn,x,y,Z,N,F,l,o,z,h,g,e,r,t⟩ := q
  have s := reflects_of_limit h (fun n a => norm_nonneg _) g
  have j := tendsto_nhds_unique t.norm (g _ (tiled H tag turn x y))
  rw [j]
  refine reflect_pair s ?_ ?_ p l o
  · intro a b d
    refine le_of_tendsto (g _ b) ?_
    filter_upwards [z,e _ b d] with n hn f
    simp only [ratio,f,div_self hn,norm_one,le_refl]
  · intro a b d
    apply le_of_tendsto_of_tendsto_of_frequently (g a b) tendsto_const_nhds
    exact ((r a b d).and_eventually z).mono fun _ j => repeated_bound j.1 j.2

theorem volume {f : ℕ → ℂ} (l : Tendsto f atTop (𝓝 v))
    (t : ∃ᶠ i in atTop, torus κ (f i)) (p : 0 ≤ κ) : ‖v‖ ≤ κ ^ 2 :=
  le_of_tendsto_of_tendsto_of_frequently l.norm tendsto_const_nhds
    (t.mono fun _ h => extract_torus h p)

end
end TargetThinVolume

#print axioms TargetThinVolume.extract_torus
#print axioms TargetThinVolume.volume
