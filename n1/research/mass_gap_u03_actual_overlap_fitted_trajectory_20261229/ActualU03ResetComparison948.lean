import Mathlib

/-! Original November (123.8): simultaneous array+coupling reset,
on the shared history below depth g, with identical actual increments.
All source quantities are nonnegative absolute errors, not chosen anew. -/
noncomputable section
namespace XuGap.ActualU03ResetComparison948
open Finset

/-- At the same reference coupling the difference of inverse coupling
is the partial sum of actual matching increments. -/
theorem matched_reset (g : ℕ) (F B w r D δ : ℕ → ℝ)
    (hF : ∀ s≤g,F s≤2*w s)
    (hB : ∀ s≤g,B s≤2*r s)
    (hsum : ∀ s≤g, B s≤∑ j∈range s,δ j)
    (hbudget : ∀ s≤g,∑ j∈range s,D j≤r s/400)
    (hstep : ∀ j<g,∀ a:ℝ,0≤a→F (j+1)≤a*w (j+1)→B (j+1)≤a*r (j+1)→
      F j≤(a/2)*w j ∧ δ j≤200*a*D j) :
    ∀ t s, s+t≤g →
      F s≤(2:ℝ)*(1/2)^t*w s ∧ B s≤(2:ℝ)*(1/2)^t*r s := by
  intro t
  induction t with
  | zero =>
    intro s hs
    have hs' : s≤g := by omega
    simpa using And.intro (hF s hs') (hB s hs')
  | succ t ih =>
    intro s hs
    let a:ℝ:=2*(1/2)^t
    have ha:0≤a := by positivity
    obtain ⟨hf,hb⟩:=ih (s+1) (by omega)
    have ht:=hstep s (by omega) a ha hf hb
    have hδ : ∀ j∈range s, δ j≤200*a*D j := by
      intro j hj
      have hj':j<s:=mem_range.mp hj
      obtain ⟨hfj,hbj⟩:=ih (j+1) (by omega)
      exact (hstep j (by omega) a ha hfj hbj).2
    have hBsum : B s≤(a/2)*r s := calc
      B s≤∑ j∈range s,δ j:=hsum s (by omega)
      _≤∑ j∈range s,200*a*D j:=Finset.sum_le_sum hδ
      _=200*a*(∑ j∈range s,D j):=by rw [Finset.mul_sum]
      _≤200*a*(r s/400):=mul_le_mul_of_nonneg_left (hbudget s (by omega)) (by positivity)
      _=(a/2)*r s:=by ring
    constructor
    · calc F s≤(a/2)*w s:=ht.1
           _=2*(1/2)^(t+1)*w s:=by dsimp [a]; rw [pow_succ]; ring
    · calc B s≤(a/2)*r s:=hBsum
           _=2*(1/2)^(t+1)*r s:=by dsimp [a]; rw [pow_succ]; ring

end XuGap.ActualU03ResetComparison948
end
#print axioms XuGap.ActualU03ResetComparison948.matched_reset
