import TimeForms.Chord

/-! Approximate midpoint convexity costs at most η J² on a finite interval. -/
noncomputable section
namespace TimeForms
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
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}

theorem max_principle {a : ℕ → ℝ} {J : ℕ} {η : ℝ} (e : 0 < η)
    (h : ∀ j ∈ Finset.range J, 0 < j → 2 * a j ≤ a (j-1) + a (j+1) + η)
    (k : ℕ) (hk : k ≤ J) :
    a k ≤ max (a 0) (a J) + η * (J:ℝ)^2 := by
  let b (j : ℕ) := a j + η * (j:ℝ)^2
  obtain ⟨j,hj,t⟩ := Finset.exists_max_image (Finset.range (J+1)) b ⟨0,by simp⟩
  have g : a k ≤ b j :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ η * (k:ℝ)^2)).trans
      (t k (Finset.mem_range.mpr (by omega)))
  rw [Finset.mem_range] at hj
  by_cases q : j = 0
  · rw [q] at g
    simp [b] at g
    exact g.trans ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  by_cases u : j = J
  · rw [u] at g
    exact g.trans (add_le_add_right (le_max_right _ _) _)
  have v := h j (Finset.mem_range.mpr (by omega)) (by omega)
  have x := t (j-1) (Finset.mem_range.mpr (by omega))
  have y := t (j+1) (Finset.mem_range.mpr (by omega))
  simp only [b, Nat.cast_add,Nat.cast_one,Nat.cast_sub (show 1 ≤ j by omega)] at x y
  exfalso
  linarith

#print axioms TimeForms.max_principle

end TimeForms
end
