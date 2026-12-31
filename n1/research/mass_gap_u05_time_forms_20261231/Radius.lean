import TimeForms.Half

/-! Bounds on all coordinates and uniform separation under rigid motion. -/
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

def radius (w : Word) (M : ℝ) : Prop :=
  ∀ p ∈ w, ∀ x ∈ tsupport p.2, ∀ μ, |x μ| ≤ M

theorem radius_of (h : FieldNodes.Ordered w) : ∃ M : ℝ, 0 < M ∧ radius w M := by
  obtain ⟨a,e⟩ := sepA_ball w (time_separated h)
  refine ⟨max 1 a,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro p hp x hx μ
  have g := PiLp.norm_apply_le x μ
  rw [Real.norm_eq_abs] at g
  exact g.trans ((mem_closedBall_zero_iff.mp (e p hp hx)).trans (le_max_right _ _))

theorem fixed_box (tr : Trajectory) (h : FieldNodes.Ordered w) :
    ∀ᶠ i in atTop, box tr i w := by
  obtain ⟨d,s,_,_,g⟩ := sepA_inside tr (time_separated h) 1 one_pos
  exact g.mono fun _ e => in_box s e

theorem radius_push {M : ℝ} (h : radius w M) (t : ℝ) : radius (pushed t w) (M + |t|) := by
  intro p hp x hx μ
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have a := h q hq _ (shiftT_supp hx) μ
  rw [PiLp.sub_apply] at a
  have b : |along t μ| ≤ |t| := by
    rw [along_apply]
    split <;> simp
  linarith [abs_sub_abs_le_abs_sub (x μ) (along t μ)]

theorem early_push (g : Grid D) (h : FieldNodes.Ordered w) :
    ∃ j : ℕ, FieldNodes.Positive (pushed (j*D.a₀) w) := by
  obtain ⟨M,_,a⟩ := radius_of h
  obtain ⟨j,q,_⟩ := g.cells M
  refine ⟨j,pushed_ordered _ h,?_⟩
  intro p hp x hx
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have b := (abs_le.mp (a r hr _ (shiftT_supp hx) 0)).1
  rw [PiLp.sub_apply,along_time] at b
  linarith

#print axioms TimeForms.radius
#print axioms TimeForms.radius_of
#print axioms TimeForms.fixed_box
#print axioms TimeForms.radius_push
#print axioms TimeForms.early_push

end TimeForms
end
