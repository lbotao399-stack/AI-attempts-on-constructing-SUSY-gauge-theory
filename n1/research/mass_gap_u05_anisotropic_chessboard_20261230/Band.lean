import StripBound.Axis

/-! Margins on the faces of a rectangular strip. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
def Band (μ : Fin 4) (a b : ℝ) (w : Word) : Prop :=
  ∀ p ∈ w, ∀ x ∈ tsupport p.2, a ≤ x μ ∧ x μ ≤ b

theorem Band.nil (μ : Fin 4) (a b : ℝ) : Band μ a b [] :=
  fun _ h => (List.not_mem_nil h).elim

theorem Band.join (h : Band μ a b u) (k : Band μ a b v) : Band μ a b (u ++ v) := by
  intro p hp
  exact (List.mem_append.1 hp).elim (h p) (k p)

theorem Band.widen {a' b' : ℝ} (h : Band μ a b w) (l : a' ≤ a) (r : b ≤ b') :
    Band μ a' b' w := by
  intro p hp x hx
  have g := h p hp x hx
  exact ⟨l.trans g.1,g.2.trans r⟩

theorem Band.slide_own (h : Band μ a b w) (t : ℝ) :
    Band μ (a+t) (b+t) (slide μ t w) := by
  intro p hp x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
  have g := h q hq _ (shiftT_supp hx)
  simp only [PiLp.sub_apply,component,ite_true] at g
  constructor <;> linarith

theorem Band.slide_other (h : Band ν a b w) (e : ν ≠ μ) (t : ℝ) :
    Band ν a b (slide μ t w) := by
  intro p hp x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 hp
  have g := h q hq _ (shiftT_supp hx)
  simpa only [PiLp.sub_apply,component,if_neg e,sub_zero] using g

theorem Band.flip_own (h : Band μ a b w) (θ : Fin 4 → Label → Label) :
    Band μ (-b) (-a) (reflW θ μ w) := by
  intro p hp x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  have g := h q hq _ (reflT_supp hx)
  simp only [flip_apply,ite_true] at g
  constructor <;> linarith

theorem Band.flip_other (h : Band ν a b w) (e : ν ≠ μ) (θ : Fin 4 → Label → Label) :
    Band ν a b (reflW θ μ w) := by
  intro p hp x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
  have g := h q hq _ (reflT_supp hx)
  simpa only [flip_apply,if_neg e] using g

theorem across {p q : Mark} (h : ∀ x ∈ tsupport p.2, x μ ≤ b)
    (k : ∀ y ∈ tsupport q.2, b+δ ≤ y μ) : Sep δ p q := by
  intro x hx y hy
  refine le_trans ?_ (PiLp.norm_apply_le (x-y) μ)
  rw [PiLp.sub_apply, Real.norm_eq_abs]
  exact le_trans (by linarith [h _ hx,k _ hy] : δ ≤ -(x μ - y μ)) (neg_le_abs _)

theorem Band.clear {a' b' : ℝ} (h : Band μ a b u) (k : Band μ a' b' v)
    (gap : b + δ ≤ a') : ∀ p ∈ u, ∀ q ∈ v, Sep δ p q := by
  intro p hp q hq
  exact across (fun x hx => (h p hp x hx).2)
    fun y hy => gap.trans (k q hq y hy).1

#print axioms StripBound.Band
#print axioms StripBound.Band.nil
#print axioms StripBound.Band.join
#print axioms StripBound.Band.widen
#print axioms StripBound.Band.slide_own
#print axioms StripBound.Band.slide_other
#print axioms StripBound.Band.flip_own
#print axioms StripBound.Band.flip_other
#print axioms StripBound.across
#print axioms StripBound.Band.clear

end StripBound
end
