import MassLift.Volume

/-! The positive half gives a common support margin after reversal. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

def upperHalf (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) (w : Word) : Prop :=
  (∀ p ∈ w, p.1 ∈ D.G) ∧ Inside tr i δ w ∧
    (∀ p ∈ w, ∀ x ∈ tsupport p.2, δ ≤ x μ) ∧ w.Pairwise (Sep δ)

theorem reflected_box {w : Word} {i : ℕ} {μ : Fin 4} {δ : ℝ}
    (h : upperHalf D i μ δ w) : Inside tr i δ (reflW D.θ μ w) := by
  intro p hp x hx j
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  have e := h.2.1 q hq _ (reflT_supp hx) j
  rw [flip_apply] at e
  split at e <;> simpa using e

theorem reflected_sep (θ : Fin 4 → Label → Label) (μ : Fin 4) {δ : ℝ}
    {w : Word} (h : w.Pairwise (Sep δ)) : (reflW θ μ w).Pairwise (Sep δ) := by
  unfold reflW
  rw [List.pairwise_reverse,List.pairwise_map]
  refine h.imp fun {p q} hpq x hx y hy => ?_
  have e := hpq.symm _ (reflT_supp hx) _ (reflT_supp hy)
  rwa [← map_sub,LinearIsometryEquiv.norm_map] at e

theorem joined_half {w u : Word} {i : ℕ} {μ : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    (hw : upperHalf D i μ δ w) (hu : upperHalf D i μ δ u) :
    Inside tr i δ (reflW D.θ μ w ++ u) ∧ (reflW D.θ μ w ++ u).Pairwise (Sep δ) := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with a|b
    · exact reflected_box hw p a
    · exact hu.2.1 p b
  rw [List.pairwise_append]
  refine ⟨reflected_sep _ _ hw.2.2.2,hu.2.2.2,?_⟩
  intro p hp q hq x hx y hy
  obtain ⟨p',hp',rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  have a := hw.2.2.1 p' hp' _ (reflT_supp hx)
  have b := hu.2.2.1 q hq y hy
  rw [flip_apply, if_pos rfl] at a
  refine le_trans ?_ (PiLp.norm_apply_le (x-y) μ)
  rw [PiLp.sub_apply,Real.norm_eq_abs]
  exact le_trans (by linarith : δ ≤ -(x μ-y μ)) (neg_le_abs _)

#print axioms MassLift.upperHalf
#print axioms MassLift.reflected_box
#print axioms MassLift.reflected_sep
#print axioms MassLift.joined_half

end MassLift
end
