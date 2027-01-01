import TimeForms.Endpoint

/-! Eventual existence of an arbitrarily long mesh with end in a fixed collar. -/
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

theorem long_mesh (g : Grid D) (M : ℝ) (q k : ℕ) :
    ∀ᶠ i in atTop, M + q * D.a₀ < tr.side i / 2 ∧
      ∃ J : ℕ, k ≤ J ∧ tr.side i / 2 = ((J:ℝ)+q)*D.a₀ := by
  filter_upwards [grid_halves g,tr.side_lim.eventually_gt_atTop (2*(M+q*D.a₀)),
      tr.side_lim.eventually_gt_atTop (2*((k:ℝ)+q)*D.a₀)] with i e a b
  obtain ⟨H,h⟩ := e
  have f : ((k:ℝ)+q)*D.a₀ < H * D.a₀ := by linarith
  have t := lt_of_mul_lt_mul_right f g.pos.le
  have u : k + q < H := by exact_mod_cast t
  refine ⟨by linarith,H-q,by omega,?_⟩
  rw [Nat.cast_sub (by omega : q ≤ H),sub_add_cancel,h]

theorem mesh_range (g : Grid D) {q J : ℕ} {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ D.a₀)
    (hq : M + D.a₀ + 1 ≤ q * D.a₀)
    (hl : tr.side i / 2 = ((J:ℝ)+q)*D.a₀) (j : ℕ) (hj : j ≤ J) :
    0 ≤ tick D.a₀ r j ∧ tick D.a₀ r j + M + 1 ≤ tr.side i / 2 := by
  have hd := g.pos
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hd.le
  unfold tick
  exact ⟨by positivity,by linarith⟩

#print axioms TimeForms.long_mesh
#print axioms TimeForms.mesh_range

end TimeForms
end
