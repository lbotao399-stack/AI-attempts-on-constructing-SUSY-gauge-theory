import MassBridge.TimePositive

/-! Use one normalization for both trajectories. This lets a single unit-word comparison control arbitrary fixed tests. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}
variable {σ : Trajectory} {R' : Renormalization σ} {D₀ : Notes tr}

theorem factor_apart (r : ℕ) (hf : Apart ρ ε f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Fin k → Test, Apart ρ ε g ∧ (∀ j, ∀ q ≤ r, SchwartzMap.seminorm ℂ 0 q (g j) ≤ 1) ∧
      ∃ c : Fin k → ℂ, f = fun j => c j • g j := by
  set t : Fin k → ℝ := fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ with ht
  have h0 : ∀ j, 0 < t j := fun j => by have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) (f j); simp only [t]; linarith
  have hs : ∀ j, tsupport (((t j)⁻¹ : ℂ) • f j) ⊆ tsupport (f j) := fun j =>
    closure_mono fun x hx h => hx (by simp [h])
  refine ⟨fun j => ((t j)⁻¹ : ℂ) • f j, ⟨fun j => (hs j).trans (hf.1 j), fun j j' hj x hx y hy =>
    hf.2 j j' hj x (hs j hx) y (hs j' hy)⟩, fun j q hq => ?_, fun j => (t j : ℂ),?_⟩
  · rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (h0 j).le, inv_mul_le_one₀ (h0 j)]
    exact (le_norms hq _).trans (by simp only [t]; linarith)
  · funext j
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (h0 j).ne'), one_smul]

theorem undo_scale (a : Fin k → ℂ) (V : Fin k → Label)
    (h : Tendsto (fun N => readings R i N k V g - readings R' i N k V g) atTop (𝓝 0)) :
    Tendsto (fun N => readings R i N k V (fun j => a j • g j) -
      readings R' i N k V (fun j => a j • g j)) atTop (𝓝 0) := by
  simpa only [readings_scale, mul_zero, mul_sub] using h.const_mul (∏ j, a j)

#print axioms MassBridge.factor_apart
#print axioms MassBridge.undo_scale

end MassBridge
end
