import XuGap.DampSymbol
import XuGap.CyclicGraph

/-!
# Cancelling an energy weight inside a positive energy band
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}

theorem JointSpectrum.damp_step (c : ℝ) :
    S.damp 1 * (S.cut c + S.axisMoment 0 c) = S.cut c := by
  have q := (energySymbol_bounded c).plus (momentum_bounded 0 c)
  rw [damp,cut,axisMoment,← S.read_addition (energySymbol_bounded _) (momentum_bounded _ _),
    ← S.mul (dampSymbol_bounded _) q]
  apply S.congr ((dampSymbol_bounded _).product q) (energySymbol_bounded _)
  intro p hp
  have ha := (norm_nonneg _).trans hp
  by_cases h : p.1 ≤ c
  · have ht : (1 : ℂ) + p.1 ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + p.1 ≠ 0)
    simp [dampSymbol,energySymbol,momentumSymbol,component_zero,h,hp,max_eq_left ha,ht]
  simp [energySymbol,momentumSymbol,h]

theorem JointSpectrum.damp_axis (m : ℕ) (c : ℝ) :
    Commute (S.damp m) (S.cut c + S.axisMoment 0 c) :=
  (S.damp_cut m c).add_right (S.borel_commute (dampSymbol_bounded _) (momentum_bounded _ _))

theorem JointSpectrum.damp_power (m n : ℕ) (c : ℝ) :
    Commute (S.damp m) (S.powerCut n c) := by
  induction n with
  | zero => exact S.damp_cut m c
  | succ n ih => exact (S.damp_axis m c).mul_right ih

theorem JointSpectrum.damp_cancel (m : ℕ) (hc : 0 < c) :
    S.damp m * S.powerCut m c = S.cut c := by
  induction m with
  | zero => rw [powerCut,damp_zero,one_mul]
  | succ m ih =>
    rw [powerCut,damp_add,mul_assoc,← mul_assoc (S.damp 1),damp_step,
      (S.power_family m).left hc le_rfl,ih]

theorem JointSpectrum.power_cancel (m : ℕ) (hc : 0 < c) :
    S.powerCut m c * S.damp m = S.cut c :=
  (S.damp_power m m c).eq.symm.trans (S.damp_cancel m hc)

#print axioms XuGap.JointSpectrum.damp_step
#print axioms XuGap.JointSpectrum.damp_axis
#print axioms XuGap.JointSpectrum.damp_power
#print axioms XuGap.JointSpectrum.damp_cancel
#print axioms XuGap.JointSpectrum.power_cancel

end XuGap
