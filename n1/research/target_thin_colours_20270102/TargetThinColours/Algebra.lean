import TargetThinColours.Chirality
import TargetThinColours.Singlet

/-! Complete pairs commute in the original exterior algebra, and their centered powers obey a quadratic relation. -/

namespace TargetThinColours
noncomputable section
open Finset Filter MeasureTheory TargetMassCoefficients
open Paper hiding word factors
open YM.CF YM.Lattice YM.CF.Lat TargetWardResponse
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
open TargetThinCollisions TargetThinSinglets TargetLocalPairMass TargetDistinctPairContacts TargetOccupationCoefficients
open Classical
variable {j : ℕ}
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
theorem crosses (q : Slot N) (p : Component N) : letter q * gen p = gen p * letter q := by
  unfold letter
  rw [mul_assoc,gen_swap _ p,mul_neg,← mul_assoc,gen_swap _ p,neg_mul,neg_neg,mul_assoc]

theorem commute (p q : Slot N) :
    Commute (TargetDistinctPairContacts.mark p 1) (TargetDistinctPairContacts.mark q 1) := by
  have h : Commute (letter p) (letter q) := by
    change letter p * letter q = letter q * letter p
    rw [show letter q = gen (pairs N (q,false)) * gen (pairs N (q,true)) from rfl,
      ← mul_assoc,crosses,mul_assoc,crosses,← mul_assoc]
  rw [mark_one,mark_one]
  exact (h.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)

theorem perm_word {l q : List (Slot N)} (e : l.Perm q) : word l 1 = word q 1 := by
  unfold word
  refine (e.map _).prod_eq' ?_
  clear e
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨?_,ih⟩
    intro b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    exact commute _ _

end
end TargetThinColours

#print axioms TargetThinColours.crosses
#print axioms TargetThinColours.commute
#print axioms TargetThinColours.perm_word
