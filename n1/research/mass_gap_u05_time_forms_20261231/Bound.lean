import TimeForms.Under

/-! A diagonal at arbitrary distance is controlled by two compact endpoint families. -/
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

theorem under_mesh (g : Grid D) (f : FaceInputs D) (a : FieldNodes.Positive w)
    (ar : radius w M) (hp : 0 < M) {q : ℕ} {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ D.a₀)
    (hq : M + D.a₀ + 1 ≤ q * D.a₀) (k : ℕ) :
    under D (front D w (tick D.a₀ r k)) (front D w r) (back D w (q*D.a₀-r)) := by
  obtain ⟨d,hd,t⟩ := collar (tr := tr) ar a
  filter_upwards [long_mesh g M q k,f.periods] with i m h ε hε
  obtain ⟨hm,J,hk,hl⟩ := m
  obtain ⟨η,hη,u⟩ := error_scale J hε
  have z : ∀ j ≤ J, Strict tr i 0 d Set.univ (pushed (tick D.a₀ r j) w) := by
    intro j hj
    obtain ⟨v,s⟩ := mesh_range g hr hu hq hl j hj
    exact t i _ v s
  filter_upwards [mesh h g hd z hη k hk,grid_fits g] with N b x
  unfold diag at b
  rw [mesh_endpoint g ar hp hr hu hq hl hm x] at b
  exact b.trans (add_le_add_left u _)

theorem Reads.endpoint (r : Reads D S) (g : Grid D) (f : FaceInputs D)
    (a : FieldNodes.Positive w) (ar : radius w M) (hp : 0 < M)
    {q : ℕ} (hq : M + D.a₀ + 1 ≤ q * D.a₀) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ D.a₀)
    (k : ℕ) :
    (FieldNodes.val S (front D w (tick D.a₀ s k))).re ≤
      max (FieldNodes.val S (front D w s)).re (FieldNodes.val S (back D w (q*D.a₀-s))).re := by
  have hd := g.pos
  exact r.under (front_ordered _ a (by unfold tick; positivity))
    (front_ordered _ a hs) (back_ordered _ a.1 ar (by linarith))
    (under_mesh g f a ar hp hs hu hq k)

#print axioms TimeForms.under_mesh
#print axioms TimeForms.Reads.endpoint

end TimeForms
end
