import PairedWords.LinkPlane

/-! Describe small independent changes of a word without a choice of indexing for the two halves. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}

def adjacent (δ : ℝ) (p q : Mark) : Prop :=
  q.1 = p.1 ∧ tsupport q.2 ⊆ region p.2 (δ/4)

def NearList (δ : ℝ) := List.Forall₂ (adjacent δ)

variable {δ : ℝ} {u v w : Word}

theorem near_split (h : NearList δ (u ++ v) w) :
    ∃ s t, w = s ++ t ∧ NearList δ u s ∧ NearList δ v t := by
  induction u generalizing w with
  | nil => exact ⟨[],w,rfl,.nil,h⟩
  | cons p u ih =>
    rw [List.cons_append] at h
    cases h with
    | cons e f =>
      obtain ⟨s,t,rfl,hs,ht⟩ := ih f
      exact ⟨_ :: s,t,rfl,.cons e hs,ht⟩

theorem near_mem (h : NearList δ v w) {q : Mark} (hq : q ∈ w) :
    ∃ p ∈ v, adjacent δ p q := by
  induction h with
  | nil => simp at hq
  | @cons p r v w e _ ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨p,by simp,e⟩
    · obtain ⟨x,hx,he⟩ := ih hq
      exact ⟨x,List.mem_cons_of_mem p hx,he⟩

theorem near_sep (h : NearList δ v w) (hs : v.Pairwise (Sep δ)) :
    w.Pairwise (Sep (δ/2)) := by
  induction h with
  | nil => exact .nil
  | @cons p q v w e h ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    refine List.pairwise_cons.mpr ⟨?_,ih hb⟩
    intro r hr x hx y hy
    obtain ⟨s,hs,er⟩ := near_mem h hr
    exact region_sep (ha s hs) (e.2 hx) (er.2 hy)

theorem near_inside {i : ℕ} (h : NearList δ v w) (hv : Inside tr i δ v) :
    Inside tr i (δ/2) w := by
  intro r hr x hx
  obtain ⟨p,hp,e⟩ := near_mem h hr
  exact region_inside hv hp (e.2 hx)

#print axioms PairedWords.adjacent
#print axioms PairedWords.NearList
#print axioms PairedWords.near_split
#print axioms PairedWords.near_mem
#print axioms PairedWords.near_sep
#print axioms PairedWords.near_inside

end PairedWords
end
