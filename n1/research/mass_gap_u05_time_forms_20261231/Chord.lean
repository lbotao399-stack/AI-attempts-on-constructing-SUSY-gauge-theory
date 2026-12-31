import TimeForms.Cross

/-! The direction (1,−1) gives the discrete second difference, at a fixed period. -/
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

theorem close_direction {A : Fin 2 → Fin 2 → ℂ} {η : ℝ} (q : CloseForm A ![1,-1] η) :
    (A 0 1).re + (A 1 0).re ≤ (A 0 0).re + (A 1 1).re + η := by
  obtain ⟨x,hx,g⟩ := q
  have e := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans g)
  simp [quadratic,Fin.sum_univ_two] at e
  linarith

def diag (D : Notes tr) (i N : ℕ) (w : Word) (s : ℝ) :=
  (corrAO (restore D) i N (front D w s)).re

theorem convex_chord (h : WholePeriod D i) (g : Grid D) (e : 0 < δ)
    (a : Strict tr i 0 δ Set.univ (pushed (s-D.a₀) w))
    (b : Strict tr i 0 δ Set.univ (pushed s w))
    (c : Strict tr i 0 δ Set.univ (pushed (s+D.a₀) w)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, 2 * diag D i N w s ≤
      diag D i N w (s-D.a₀) + diag D i N w (s+D.a₀) + η := by
  let W : Fin 2 → Word := ![pushed (s-D.a₀) w,pushed (s+D.a₀) w]
  have q : ∀ j, Strict tr i 0 δ Set.univ (W j) := by
    intro j
    fin_cases j
    · exact a
    · exact c
  filter_upwards [grid_fits g,h 0 δ e 2 W q ![1,-1] η hη] with N f u
  obtain ⟨l,r⟩ := middle (restore D) D f (in_box e a.2.1) (in_box e b.2.1) (in_box e c.2.1)
  have t := close_direction u
  change (corrAO (restore D) i N (cross D w (s-D.a₀) (s+D.a₀))).re +
      (corrAO (restore D) i N (cross D w (s+D.a₀) (s-D.a₀))).re ≤
      diag D i N w (s-D.a₀) + diag D i N w (s+D.a₀) + η at t
  rw [l,r] at t
  rwa [two_mul]

#print axioms TimeForms.close_direction
#print axioms TimeForms.diag
#print axioms TimeForms.convex_chord

end TimeForms
end
