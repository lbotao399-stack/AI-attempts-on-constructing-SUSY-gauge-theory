import RootAverages

noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000

open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
  [Fintype α] [Fintype ι]

/-- A sign per site and copy. -/
def siteSign (r : ι) (v : α) (s : ι × α → Bool) : ℝ := if s (r,v) then -1 else 1

def flip (a : ι × α) (s : ι × α → Bool) (b : ι × α) : Bool :=
  if b = a then !(s b) else s b

omit [Fintype α] [Fintype ι] in
theorem flipped_twice (a : ι × α) : Function.Involutive (flip a) := by
  intro s
  funext b
  by_cases h : b=a <;> simp [flip,h]

theorem mean_zero (a : ι × α) (f : (ι × α → Bool) → ℝ)
    (odd : ∀ s, f (flip a s) = - f s) : ∑ s, f s = 0 := by
  have e := Equiv.sum_comp (flipped_twice a).toPerm f
  change (∑ s, f (flip a s)) = ∑ s, f s at e
  simp only [odd,sum_neg_distrib] at e
  linarith

def crossSign (r t : ι) (v : α) (s : ι × α → Bool) := siteSign r v s * siteSign t v s

theorem cross_orth (r t : ι) (hr : r ≠ t) (u v : α) (hu : u ≠ v) :
    ∑ s, crossSign r t u s * crossSign r t v s = 0 := by
  apply mean_zero (r,u)
  intro s
  have a : siteSign r u (flip (r,u) s) = -siteSign r u s := by
    cases h : s (r,u) <;> simp [siteSign,flip,h]
  have b : siteSign t u (flip (r,u) s) = siteSign t u s := by
    simp [siteSign,flip,Ne.symm hr]
  have c : siteSign r v (flip (r,u) s) = siteSign r v s := by
    simp [siteSign,flip,Ne.symm hu]
  have d : siteSign t v (flip (r,u) s) = siteSign t v s := by
    simp [siteSign,flip,Ne.symm hr]
  unfold crossSign
  rw [a,b,c,d,neg_mul,neg_mul]

theorem single_orth (r : ι) (u v : α) (hu : u ≠ v) :
    ∑ s, siteSign r u s * siteSign r v s = 0 := by
  apply mean_zero (r,u)
  intro s
  have a : siteSign r u (flip (r,u) s) = -siteSign r u s := by
    cases h : s (r,u) <;> simp [siteSign,flip,h]
  have c : siteSign r v (flip (r,u) s) = siteSign r v s := by
    simp [siteSign,flip,Ne.symm hu]
  rw [a,c,neg_mul]

theorem single_diag (r : ι) (v : α) :
    ∑ s, siteSign r v s * siteSign r v s = (Fintype.card (ι × α → Bool):ℝ) := by
  have h (s : ι × α → Bool) : siteSign r v s * siteSign r v s = 1 := by
    cases e : s (r,v) <;> simp [siteSign,e]
  simp [h]

theorem single_energy (r : ι) (a : α → ℝ) :
    ∑ s, (∑ v, a v * siteSign r v s)^2 =
        (Fintype.card (ι × α → Bool):ℝ) * ∑ v, a v ^ 2 :=
  signed_second _ _ (single_diag r) (single_orth r)

theorem cross_diag (r t : ι) (v : α) :
    ∑ s, crossSign r t v s * crossSign r t v s = (Fintype.card (ι × α → Bool):ℝ) := by
  have h (s : ι × α → Bool) : crossSign r t v s * crossSign r t v s = 1 := by
    cases e : s (r,v) <;> cases f : s (t,v) <;> simp [crossSign,siteSign,e,f]
  simp [h]

theorem cross_energy (r t : ι) (hr : r ≠ t) (a : α → ℝ) :
    ∑ s, (∑ v, a v * crossSign r t v s)^2 =
        (Fintype.card (ι × α → Bool):ℝ) * ∑ v, a v ^ 2 :=
  signed_second _ _ (cross_diag r t) (cross_orth r t hr)

#print axioms Overlap.Conditional.siteSign
#print axioms Overlap.Conditional.flip
#print axioms Overlap.Conditional.flipped_twice
#print axioms Overlap.Conditional.mean_zero
#print axioms Overlap.Conditional.crossSign
#print axioms Overlap.Conditional.cross_orth
#print axioms Overlap.Conditional.single_orth
#print axioms Overlap.Conditional.single_diag
#print axioms Overlap.Conditional.single_energy
#print axioms Overlap.Conditional.cross_diag
#print axioms Overlap.Conditional.cross_energy

end Overlap.Conditional
