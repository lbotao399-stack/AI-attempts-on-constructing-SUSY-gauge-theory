import TimeForms.Mesh

/-! The far end of a mesh is a single fixed ordered word when the period grows. -/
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

theorem mesh_endpoint (g : Grid D) {q J : ℕ} {r : ℝ} (ar : radius w M) (hp : 0 < M)
    (hr : 0 ≤ r) (hu : r ≤ D.a₀) (hq : M + D.a₀ + 1 ≤ q * D.a₀)
    (hl : tr.side i / 2 = ((J:ℝ)+q)*D.a₀) (hm : M + q*D.a₀ < tr.side i / 2)
    (hs : fits tr N D.a₀) :
    corrAO (restore D) i N (front D w (tick D.a₀ r J)) =
    corrAO (restore D) i N (back D w (q*D.a₀-r)) := by
  have l : tr.side i / 2 = ((J+q:ℕ):ℝ)*D.a₀ := by push_cast;exact hl
  have f : fits tr N (tr.side i / 2) := l.symm ▸ fits_nat hs (J+q)
  have x : tick D.a₀ r J - tr.side i / 2 = r-q*D.a₀ := by rw [hl,tick]; ring
  have y : tr.side i / 2 - tick D.a₀ r J = q*D.a₀-r := by linarith
  have b : box tr i (pushed (tick D.a₀ r J) w) := by
    apply box_radius ar
    have hd := g.pos
    rw [tick,abs_of_nonneg (by positivity)]
    linarith
  have a : box tr i (pushed (tick D.a₀ r J - tr.side i / 2) w) := by
    apply box_radius ar
    have hd := g.pos
    rw [x,abs_of_nonpos (by linarith)]
    linarith
  have t := fold (D := D) (restore D) (i := i) rfl f b a
  rwa [y] at t

#print axioms TimeForms.mesh_endpoint

end TimeForms
end
