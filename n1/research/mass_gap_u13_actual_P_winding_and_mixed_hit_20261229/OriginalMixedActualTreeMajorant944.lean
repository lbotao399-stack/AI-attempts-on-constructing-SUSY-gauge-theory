import Mathlib.Tactic

/-! Fixed Marks/Expansion Lemma 2 actual connected K' hit
majorant. Physical support meet, not arbitrary overlap graph;
the same actual weighted labels and cover sizes are retained.
Finite truncations uniform; countable monotone passage is separate. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {L I:Type*} [Fintype L] [DecidableEq I]

def originalActualNeighbor944 (S:L→Finset I) (l:L) (w:L→ℝ):ℝ :=
  ∑ k,if (S l∩S k).Nonempty then w k else 0

theorem originalActualNeighborBudget944 (S:L→Finset I) (w:L→ℝ)
    (hw:∀ l,0≤w l) (η:ℝ) (hhit:∀ x:I,(∑ k,if x∈S k then w k else 0)≤η) :
    ∀ l,originalActualNeighbor944 S l w≤(S l).card*η:=by
  intro l
  unfold originalActualNeighbor944
  calc
    _≤∑ k,∑ x∈S l,if x∈S k then w k else 0:=by
      apply Finset.sum_le_sum
      intro k _
      by_cases h:(S l∩S k).Nonempty
      · obtain ⟨x,hx⟩:=h
        have hi:=Finset.mem_inter.mp hx
        rw [if_pos ⟨x,hx⟩]
        have hh:=Finset.single_le_sum (f:=fun x=>if x∈S k then w k else 0)
          (fun x _=>by simp only; split <;> simp_all) hi.1
        simpa [hi.2] using hh
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun x _=>by split <;> simp_all)
    _=∑ x∈S l,∑ k,if x∈S k then w k else 0:=Finset.sum_comm
    _≤∑ _x∈S l,η:=Finset.sum_le_sum fun x _=>hhit x
    _=_:=by simp

/-- Height truncation of positive rooted-tree sum with child
factorials, via the exponential overcount (allows repeats only
in the majorant). Root coefficient is the actual weighted activity. -/
def originalActualTreeHeight944 (S:L→Finset I) (a:L→ℝ):ℕ→L→ℝ
  | 0, l => a l
  | n+1, l => a l*Real.exp (originalActualNeighbor944 S l (originalActualTreeHeight944 S a n))

theorem originalActualTreeHeightBudget944 (S:L→Finset I) (a:L→ℝ)
    (n:L→ℕ) (C b η:ℝ) (_hC:0≤C) (hb:0≤b) (hη:0≤η)
    (ha:∀ l,0≤a l) (hs:∀ l,(S l).card≤C*(n l:ℝ)) (hsmall:C*η≤b)
    (hhit:∀ x:I,(∑ k,if x∈S k then a k*Real.exp (b*(n k:ℝ)) else 0)≤η) :
    ∀ h l,originalActualTreeHeight944 S a h l≤a l*Real.exp (b*(n l:ℝ)) := by
  let w:L→ℝ:=fun l=>a l*Real.exp (b*(n l:ℝ))
  have hw:∀ l,0≤w l:=fun l=>mul_nonneg (ha l) (Real.exp_nonneg _)
  have hn:=originalActualNeighborBudget944 S w hw η hhit
  intro h
  induction h with
  | zero =>
    intro l
    change a l≤a l*Real.exp (b*(n l:ℝ))
    exact le_mul_of_one_le_right (ha l) (Real.one_le_exp_iff.mpr (by positivity))
  | succ h ih =>
    intro l
    have he:originalActualNeighbor944 S l (originalActualTreeHeight944 S a h)≤
      originalActualNeighbor944 S l w:=by
      unfold originalActualNeighbor944
      apply Finset.sum_le_sum
      intro k _
      split
      · exact ih k
      · rfl
    have he2:=he.trans (hn l)
    have he3:originalActualNeighbor944 S l (originalActualTreeHeight944 S a h)≤b*(n l:ℝ):=by
      have h1:=mul_le_mul_of_nonneg_right (hs l) hη
      have h2:=mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (n l))
      nlinarith only [he2,h1,h2]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he3) (ha l)

theorem originalActualTreeHit944 (S:L→Finset I) (a:L→ℝ)
    (n:L→ℕ) (C b η:ℝ) (hC:0≤C) (hb:0≤b) (hη:0≤η)
    (ha:∀ l,0≤a l) (hs:∀ l,(S l).card≤C*(n l:ℝ)) (hsmall:C*η≤b)
    (hhit:∀ x:I,(∑ k,if x∈S k then a k*Real.exp (b*(n k:ℝ)) else 0)≤η) :
    ∀ h (x:I),(∑ k,if x∈S k then originalActualTreeHeight944 S a h k else 0)≤η:=by
  intro h x
  refine le_trans (Finset.sum_le_sum (fun k _=>?_)) (hhit x)
  split
  · exact originalActualTreeHeightBudget944 S a n C b η hC hb hη ha hs hsmall hhit h k
  · rfl

#print axioms originalActualNeighborBudget944
#print axioms originalActualTreeHeightBudget944
#print axioms originalActualTreeHit944
end
end XuGap
