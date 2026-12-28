import XuGap.HermitianMass

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Skew Majorana kernel and real ordered polynomial
-/

variable {n : ℕ}

theorem skew_form (T : Op n) (hs : star T = T) (hf : (slotSwap n).fixed T)
    (i j : Slot n) :
    (-liftSpin (n := n) spinJ * T) j i = -(-liftSpin (n := n) spinJ * T) i j := by
  let J := slotSwap n
  have t : T (J.flip j) i = conj (T i (J.flip j)) := by
    exact (congrArg (fun M : Op n => M (J.flip j) i) hs).symm
  rw [neg_mul,Matrix.neg_apply,Matrix.neg_apply,left_J,left_J,t,hf,J.opposite,J.twice]
  change -(J.coeff j * (J.coeff i * -J.coeff j * T (J.flip i) j)) = - -(J.coeff i * T (J.flip i) j)
  calc
    _ = J.coeff j * J.coeff j * (J.coeff i * T (J.flip i) j) := by ring
    _ = _ := by rw [J.square,one_mul,neg_neg]

def orderedFlip (n : ℕ) : SlotPerm (slotCount n) :=
  ((slotOrder n).symm.trans (slotSwap n).flip).trans (slotOrder n)

def orderedSign (n : ℕ) : Row (slotCount n) :=
  fun i => (slotSwap n).coeff ((slotOrder n).symm i)

theorem ordered_reality (M : Op n) (h : (slotSwap n).fixed M) :
    SpinReality (orderedMatrix M) (orderedFlip n) (orderedSign n) := by
  intro i j
  simp only [orderedMatrix,orderedSign,orderedFlip,Equiv.trans_apply,
    Equiv.symm_apply_apply]
  exact h _ _

attribute [local instance] slot_nonzero

variable [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

theorem skew_majorana (ha : gaugeDensity β U ≠ 0) :
    Skew (orderedMatrix (majoranaMatrix U m)) := by
  rw [majorana_factor]
  intro i j
  exact skew_form _ (hermitian_mass β U m ha) (fixed_mass β U m ha) _ _

theorem vacuum_real (e : Even n) (ha : gaugeDensity β U ≠ 0) :
    conj (vacuum U m) = vacuum U m := by
  obtain ⟨r,hr⟩ := slot_even n
  exact calibrated_real _ _ _ (show 2*r = slotCount n by omega)
    (ordered_reality _ (fixed_majorana β U m ha)) _
    (ordered_reality _ (fixed_majorana β U 1 ha)) (unit_mass_vacuum e U)

#print axioms XuGap.OriginalMeasure.skew_form
#print axioms XuGap.OriginalMeasure.ordered_reality
#print axioms XuGap.OriginalMeasure.skew_majorana
#print axioms XuGap.OriginalMeasure.vacuum_real

end XuGap.OriginalMeasure
