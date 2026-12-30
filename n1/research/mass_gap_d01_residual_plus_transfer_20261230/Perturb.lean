import MassLift.Volume

/-! Keep the margin from the seam and the separation of ordered words. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

def nearby (d : ℝ) (p q : Mark) : Prop :=
  q.1 = p.1 ∧ ∀ x ∈ tsupport q.2, ∃ y ∈ tsupport p.2, ‖x-y‖ ≤ d

def stepMark (v : E4) (p : Mark) : Mark := (p.1, shiftT v p.2 - p.2)

theorem nearby_self {d : ℝ} (hd : 0 ≤ d) (p : Mark) : nearby d p p :=
  ⟨rfl,fun x hx => ⟨x,hx,by simpa using hd⟩⟩

theorem nearby_shift {d : ℝ} {v : E4} (hv : ‖v‖ ≤ d) (p : Mark) :
    nearby d p (shiftM v p) := by
  refine ⟨rfl,fun x hx => ⟨x-v,shiftT_supp hx,?_⟩⟩
  simpa using hv

theorem nearby_step {d : ℝ} {v : E4} (hv : ‖v‖ ≤ d) (p : Mark) :
    nearby d p (stepMark v p) := by
  refine ⟨rfl,?_⟩
  intro x hx
  change x ∈ tsupport (shiftT v p.2 - p.2 : Test) at hx
  rw [sub_eq_add_neg] at hx
  rcases union_supp _ _ hx with a|b
  · exact (nearby_shift hv p).2 x a
  · have e : tsupport (-p.2 : Test) ⊆ tsupport p.2 :=
      closure_mono fun z h e => h (show -p.2 z = 0 by rw [e,neg_zero])
    exact (nearby_self ((norm_nonneg _).trans hv) p).2 x (e b)

theorem shift_all {d : ℝ} {v : E4} (hv : ‖v‖ ≤ d) (w : Word) :
    List.Forall₂ (nearby d) w (w.map (shiftM v)) := by
  induction w with
  | nil => exact .nil
  | cons p w ih => exact .cons (nearby_shift hv p) ih

theorem original_mem {w u : Word} {d : ℝ} (h : List.Forall₂ (nearby d) w u)
    {q : Mark} (hq : q ∈ u) : ∃ p ∈ w, nearby d p q := by
  induction h with
  | nil => simp at hq
  | @cons p t w u e h ih =>
    rcases List.mem_cons.mp hq with rfl|b
    · exact ⟨p,by simp,e⟩
    · obtain ⟨j,hj,f⟩ := ih b
      exact ⟨j,by simp [hj],f⟩

theorem perturbed {u w : Word} {i : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hin : Inside tr i δ w) (hs : w.Pairwise (Sep δ))
    (h : List.Forall₂ (nearby (δ/4)) w u) :
    u.map Prod.fst = w.map Prod.fst ∧ Inside tr i (δ/2) u ∧ u.Pairwise (Sep (δ/2)) := by
  induction h with
  | nil => simp [Inside]
  | @cons p q w u hp h ih =>
    obtain ⟨cross,pair⟩ := List.pairwise_cons.mp hs
    obtain ⟨labels,box,gap⟩ := ih (fun a ha => hin a (by simp [ha])) pair
    refine ⟨by simp [hp.1,labels],?_,List.pairwise_cons.mpr ⟨?_,gap⟩⟩
    · intro a ha x hx j
      rcases List.mem_cons.mp ha with rfl|ha
      · obtain ⟨y,hy,he⟩ := hp.2 x hx
        have hu := hin p (by simp) y hy j
        have hh := (PiLp.norm_apply_le (x-y) j).trans he
        rw [PiLp.sub_apply, Real.norm_eq_abs] at hh
        rw [abs_le] at hu hh ⊢
        constructor <;> linarith
      · exact box a ha x hx j
    · intro a ha x hx y hy
      obtain ⟨b,hb,hba⟩ := original_mem h ha
      obtain ⟨x',hx',h₁⟩ := hp.2 x hx
      obtain ⟨y',hy',h₂⟩ := hba.2 y hy
      have z := cross b hb x' hx' y' hy'
      have e : x'-y' = (x-y)+(y-y')-(x-x') := by abel
      rw [e] at z
      linarith [norm_sub_le ((x-y)+(y-y')) (x-x'), norm_add_le (x-y) (y-y')]

#print axioms MassLift.nearby
#print axioms MassLift.stepMark
#print axioms MassLift.nearby_self
#print axioms MassLift.nearby_shift
#print axioms MassLift.nearby_step
#print axioms MassLift.shift_all
#print axioms MassLift.original_mem
#print axioms MassLift.perturbed

end MassLift
end
