import TimeForms.Radius

/-! A single positive margin works for all right shifts up to a fixed collar. -/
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

theorem pushed_sep (h : w.Pairwise (Sep δ)) (t : ℝ) :
    (pushed t w).Pairwise (Sep δ) := by
  refine List.pairwise_map.mpr (h.imp ?_)
  intro p q hp x hx y hy
  have e := hp _ (shiftT_supp hx) _ (shiftT_supp hy)
  rwa [sub_sub_sub_cancel_right] at e

theorem collar {M : ℝ} (h : radius w M) (a : FieldNodes.Positive w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : ℕ) (t : ℝ), 0 ≤ t → t + M + 1 ≤ tr.side i / 2 →
      Strict tr i 0 δ Set.univ (pushed t w) := by
  obtain ⟨e,he,b⟩ := (time_upper a).margin
  obtain ⟨d,hd,hu,hs,_⟩ := sepA_inside tr (time_separated a.1) (min 1 e) (lt_min one_pos he)
  obtain ⟨d1,de⟩ := le_min_iff.mp hu
  refine ⟨d,hd,fun i t ht hM => ⟨fun _ _ => Set.mem_univ _,?_,?_,pushed_sep hs t⟩⟩
  · intro p hp x hx μ
    have v := radius_push h t p hp x hx μ
    rw [abs_of_nonneg ht] at v
    linarith
  · intro p hp x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have v := b _ hq _ (shiftT_supp hx)
    rw [PiLp.sub_apply,along_time] at v
    linarith

theorem box_radius {M t : ℝ} (h : radius w M) (b : M + |t| < tr.side i / 2) :
    box tr i (pushed t w) :=
  fun p hp x hx μ => (radius_push h t p hp x hx μ).trans_lt b

#print axioms TimeForms.pushed_sep
#print axioms TimeForms.collar
#print axioms TimeForms.box_radius

end TimeForms
end
