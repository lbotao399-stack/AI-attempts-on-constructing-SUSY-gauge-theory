import ChargedWave.Size
import SparseRunning.Before

/-! The original vacuum and the two dilated test functions are shared across all four ordered entries. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} (R : Renormalization tr) (n : Names) (f g : Test)
  (h : ℝ) (m i N : ℕ)

def measured : Label →ₗ[ℂ] Label →ₗ[ℂ] ℂ :=
  ((radius h m:ℂ)^2)⁻¹ • orderedForm R i N (dilate (radius h m) f) (dilate (radius h m) g)

def observed (u t : ℝ) : Readings :=
  channels (measured R f g h m i N) (evenMode u n.φ n.φb) (oddMode t n.φ n.φb)

theorem measured_apply (v w : Label) :
    measured R f g h m i N v w = observe (fun _ => R.corr i N) v w f g h m := rfl

theorem recover (z : Shift) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    rawSize R z n f g h m i N =
      ‖evaluate (observed R n f g h m i N u t) u⁻¹ t⁻¹‖ * scale tr h m i N := by
  unfold observed
  rw [recover_pair _ _ _ hu.ne' ht.ne', measured_apply]
  exact priced R z n.φ n.φb f g h m i N

theorem lower_lattice (z : Shift) {u t b c B : ℝ} (hu : 0 < u) (ht : 0 < t)
    (data : Bounds (observed R n f g h m i N u t) b c B) :
    c * u⁻¹ ^ 2 * scale tr h m i N ≤ 4 * rawSize R z n f g h m i N := by
  rw [recover R n f g h m i N z hu ht, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (scale_pos tr h m i N).le
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) data.cp.le).trans
    (lower data (inv_nonneg.mpr hu.le) (inv_nonneg.mpr ht.le))

theorem upper_lattice (z : Shift) {u t b c B : ℝ} (hu : 0 < u) (ht : 0 < t)
    (data : Bounds (observed R n f g h m i N u t) b c B) :
    8 * rawSize R z n f g h m i N ≤
      3 * B * (u⁻¹ ^ 2 + t⁻¹ ^ 2) * scale tr h m i N := by
  rw [recover R n f g h m i N z hu ht, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (upper data (inv_nonneg.mpr hu.le) (inv_nonneg.mpr ht.le))
    (scale_pos tr h m i N).le

end ChargedWave

#print axioms ChargedWave.measured_apply
#print axioms ChargedWave.recover
#print axioms ChargedWave.lower_lattice
#print axioms ChargedWave.upper_lattice
