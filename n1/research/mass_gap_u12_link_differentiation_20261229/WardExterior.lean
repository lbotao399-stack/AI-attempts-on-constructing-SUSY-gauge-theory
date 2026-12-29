import XuGap.WardMatrix
import XuGap.EquationDeletions

/-!
# The original occupied exterior algebra and the half-overlap equation

The operators act on the test algebra on the left, including at a rank
change of the Majorana matrix. A is the original parity-corrected removal.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {I : Type}

variable [Fintype I]

theorem erase_twice (z w : Test I) (a : Bra I) :
    leftErase z (leftErase w a) = -(remove z (remove w a)) := by
  simp only [leftErase, LinearMap.comp_apply]
  rw [parity_remove, parity_parity]

theorem erase_anti (z w : Test I) (a : Bra I) :
    leftErase z (leftErase w a) = -(leftErase w (leftErase z a)) := by
  rw [erase_twice, erase_twice, remove_anti z w]

theorem erase_neg (z : Test I) (a : Bra I) :
    leftErase (-z) a = -(leftErase z a) := by
  simp only [leftErase, LinearMap.comp_apply, map_neg (remove (I := I)),
    LinearMap.neg_apply, map_neg]

def physicalFrame (n : ℕ) : Frame ℂ (Test (Slot n)) (Bra (Slot n)) where
  k := chargePair charge
  skew := chargePair_skew charge_transpose
  add := chargePair_add charge
  C u := LinearMap.mulLeft ℂ (gen u)
  A v := leftErase (v ᵥ* charge)
  cc u v a := by
    change gen u * (gen v * a) = -(gen v * (gen u * a))
    have hu : gen u * gen v = -(gen v * gen u) := by
      simpa only [raw_apply,one_mul] using raw_anti u v (1 : Bra (Slot n))
    rw [← mul_assoc,hu,neg_mul,mul_assoc]
  aa u v := erase_anti (u ᵥ* charge) (v ᵥ* charge)
  ac u v := leftErase_step (v ᵥ* charge) u

variable {n : ℕ} [NeZero n] (U : Config n) (g : Test (Slot n))

/-- The original centered equation acting on the left of the whole word. -/
def dirac : Acting (Slot n) := (physicalFrame n).equation g (g ᵥ* overlap U)

theorem dirac_apply (x : Bra (Slot n)) :
    dirac U g x = gen (g ᵥ* overlap U) * x -
      leftErase (g ᵥ* ((1 - overlap U) * (-charge))) x := by
  change gen (g ᵥ* overlap U) * x + leftErase ((g - g ᵥ* overlap U) ᵥ* charge) x = _
  rw [delete_row, erase_neg, ← sub_eq_add_neg]

theorem dirac_zero {β : ℝ} (ha : gaugeDensity β U ≠ 0) (x : Bra (Slot n)) :
    centeredSource U (dirac U g x) = 0 := by
  rw [dirac_apply, map_sub, (dx_deletion ha g).prepend, sub_self]

#print axioms XuGap.Measured.erase_twice
#print axioms XuGap.Measured.erase_anti
#print axioms XuGap.Measured.erase_neg
#print axioms XuGap.Measured.physicalFrame
#print axioms XuGap.Measured.dirac
#print axioms XuGap.Measured.dirac_apply
#print axioms XuGap.Measured.dirac_zero

end XuGap.Measured
