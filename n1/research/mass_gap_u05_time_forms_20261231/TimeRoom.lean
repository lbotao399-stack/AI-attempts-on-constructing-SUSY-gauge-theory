import TimeForms.Common

/-! A product of closed support spaces contained in the time-ordered domain. -/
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
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}
variable {x : Fin k → E4} {ε : ℝ}
open LatticeDag.ChargeWitness
variable {Q : LatticeGap.Programme} {E : FieldNodes.Euclid Q} {y₀ : E4}

theorem room_pair {φ ψ : Test} (a : HasCompactSupport φ) (b : HasCompactSupport ψ)
    (h : ∀ x ∈ tsupport φ, ∀ y ∈ tsupport ψ, x 0 < y 0) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ tsupport φ, ∀ y ∈ tsupport ψ, x 0 + δ < y 0 := by
  rcases (tsupport φ ×ˢ tsupport ψ).eq_empty_or_nonempty with e|e
  · exact Eventually.of_forall fun _ x hx y hy =>
      False.elim (by
        have f : (x,y) ∈ tsupport φ ×ˢ tsupport ψ := ⟨hx,hy⟩
        rw [e] at f
        exact f)
  obtain ⟨p,u,v⟩ := (a.isCompact.prod b.isCompact).exists_isMinOn e
    (f := fun p : E4 × E4 => p.2 0 - p.1 0) (by fun_prop)
  filter_upwards [gt_mem_nhds (sub_pos.mpr (h p.1 u.1 p.2 u.2))] with δ hd x hx y hy
  have w : p.2 0 - p.1 0 ≤ y 0 - x 0 := v (show (x,y) ∈ _ from ⟨hx,hy⟩)
  linarith

theorem coord_abs {x : E4} {r : ℝ} (h : x ∈ Metric.closedBall (0:E4) r) (μ : Fin 4) :
    |x μ| ≤ r := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x μ).trans (mem_closedBall_zero_iff.mp h)

theorem enlarge_pair {φ ψ : Test} (hd : 0 < δ)
    (h : ∀ x ∈ tsupport φ, ∀ y ∈ tsupport ψ, x 0 + δ < y 0)
    (x : E4) (hx : x ∈ region φ (δ/4)) (y : E4) (hy : y ∈ region ψ (δ/4)) :
    x 0 < y 0 := by
  obtain ⟨x,hx,u,hu,rfl⟩ := hx
  obtain ⟨y,hy,v,hv,rfl⟩ := hy
  change (x+u) 0 < (y+v) 0
  rw [PiLp.add_apply,PiLp.add_apply]
  linarith [h x hx y hy,(abs_le.mp (coord_abs hu 0)).2,(abs_le.mp (coord_abs hv 0)).1]

#print axioms TimeForms.room_pair
#print axioms TimeForms.coord_abs
#print axioms TimeForms.enlarge_pair

end TimeForms
end
