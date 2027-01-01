import ThermalWords.Return

/-! Put additional even powers on the left of a mode, then expand the recurrence. The budget is the sum of the power index and the mode. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open XuGap.ActualU1SourceWellDefinedU01
variable {d k : ℕ} {x y : Site n} {V : Config n}

def augmented (H : Op n) (r k : ℕ) := H^(2*r) * harmonic H k

omit [NeZero n] in
theorem augment_step (H A : Op n) (r : ℕ) :
    H^(2*r) * (reduced H * A) =
      ((1/28:ℝ):ℂ) • (((113/4:ℝ):ℂ) • (H^(2*r) * A) - H^(2*(r+1)) * A) := by
  rw [← mul_assoc,reduced,mul_smul_comm,mul_sub,mul_smul_comm,mul_one,
    smul_mul_assoc,sub_mul,smul_mul_assoc,← pow_add,show 2*r+2 = 2*(r+1) by omega]

omit [NeZero n] in
theorem augmented_one (H : Op n) (r : ℕ) :
    augmented H r 1 = ((1/28:ℝ):ℂ) •
      (((113/4:ℝ):ℂ) • H^(2*r) - H^(2*(r+1))) := by
  rw [augmented,harmonic,← mul_one (reduced H),augment_step,mul_one,mul_one]

omit [NeZero n] in
theorem augmented_two (H : Op n) (r k : ℕ) :
    augmented H r (k+2) = ((2:ℝ):ℂ) • (((1/28:ℝ):ℂ) •
      (((113/4:ℝ):ℂ) • augmented H r (k+1) - augmented H (r+1) (k+1))) -
        augmented H r k := by
  rw [augmented,harmonic,mul_sub,mul_smul_comm,augment_step]
  rfl

theorem local_augmented (h : sameBall d x U V) (a : Fin 4 × Fin 3) :
    ∀ k r, r+k ≤ d →
      augmented (wilsonH U) r k (x,a) (x,a) = augmented (wilsonH V) r k (x,a) (x,a)
  | 0,r,e => by
    simp only [augmented,harmonic,mul_one]
    exact closed_walk h a e
  | 1,r,e => by
    rw [augmented_one,augmented_one]
    simp only [Matrix.smul_apply,Matrix.sub_apply,closed_walk h a e,
      closed_walk h a (show r ≤ d by omega)]
  | k+2,r,e => by
    rw [augmented_two,augmented_two]
    simp only [Matrix.smul_apply,Matrix.sub_apply,
      local_augmented h a (k+1) r (by omega),
      local_augmented h a (k+1) (r+1) (by omega),
      local_augmented h a k r (by omega)]

#print axioms ThermalWords.augmented
#print axioms ThermalWords.augment_step
#print axioms ThermalWords.augmented_one
#print axioms ThermalWords.augmented_two
#print axioms ThermalWords.local_augmented

end ThermalWords
end
