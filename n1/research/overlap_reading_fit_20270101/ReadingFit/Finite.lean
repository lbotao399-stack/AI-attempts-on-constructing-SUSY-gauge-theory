import ReadingFit.Bilinear

/-! Any given finite positive order suffices. A finite stencil agrees with the formal inverse through that order, before and after rotation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

variable (K : Kernel) (M : ℕ) [NeZero M]

def actualWeights (d : ℕ) (j : Spin) := stencil d (seed K M j 0)
def actualPair (d : ℕ) := localArray (actualWeights K M d 0) (actualWeights K M d 1)

theorem actual_slot {d : ℕ} (j : Spin) (a : Fin 3) (p : Atom) (h : degree p ≤ d) :
    siteRow (actualWeights K M d j) a p = seed K M j a p := by
  rw [seed_colour K M j a,siteRow,actualWeights,stencil_deg _ _ _ h]
  rfl

theorem actual_two {d : ℕ} (p q : Atom) (h : degree p + degree q ≤ d) :
    actualPair K M d [p,q] = pairSeeds K M [p,q] := by
  simp only [actualPair,localArray,pairSeeds,Finset.sum_apply,alternating,
    actual_slot K M _ _ p (show degree p ≤ d by omega),
    actual_slot K M _ _ q (show degree q ≤ d by omega)]

theorem actual_short (d : ℕ) :
    Before weight (7+2*d) (actualPair K M d - pairSeeds K M) := by
  intro l h
  rw [Pi.sub_apply,sub_eq_zero]
  match l with
  | [] | [_] | _::_::_::_ =>
    simp [actualPair,localArray,pairSeeds,Finset.sum_apply,alternating]
  | [p,q] =>
    apply actual_two
    simp only [weight] at h
    omega

end ReadingFit

#print axioms ReadingFit.actual_slot
#print axioms ReadingFit.actual_two
#print axioms ReadingFit.actual_short
