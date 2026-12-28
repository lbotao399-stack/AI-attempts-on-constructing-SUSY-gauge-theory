import XuGap.DampKernel

/-!
# A compatible increase of the Wilson order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable (D : H →L[ℂ] H) (k : ℕ)

theorem JointSpectrum.cancel_larger (m : ℕ) (hc : 0 < c) :
    S.damp k * S.powerCut (m+k) c = S.powerCut m c := by
  induction k with
  | zero => rw [damp_zero,one_mul,Nat.add_zero]
  | succ k ih =>
    change S.damp (k+1) * S.powerCut ((m+k)+1) c = _
    rw [powerCut,damp_add,mul_assoc,← mul_assoc (S.damp 1),damp_step,
      (S.power_family _).left hc le_rfl,ih]

theorem JointSpectrum.raise_order (m : ℕ) (hc : 0 < c) :
    S.restore (m+k) (S.lower k D) c = S.restore m D c := by
  rw [restore_eq,lower_eq,← mul_assoc,← mul_assoc,← (S.damp_power k (m+k) c).eq,
    S.cancel_larger k m hc,mul_assoc _ (S.damp _) _,S.cancel_larger k m hc,restore_eq]

theorem JointSpectrum.raise_to (h : m ≤ n) (hc : 0 < c) :
    S.restore n (S.lower (n-m) D) c = S.restore m D c := by
  simpa only [Nat.add_sub_of_le h] using S.raise_order D (n-m) m hc

#print axioms XuGap.JointSpectrum.cancel_larger
#print axioms XuGap.JointSpectrum.raise_order
#print axioms XuGap.JointSpectrum.raise_to

end XuGap
