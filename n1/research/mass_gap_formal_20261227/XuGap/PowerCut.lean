import XuGap.ChargeFamily
import XuGap.ClockMotion

/-!
# The energy weights in the spacelike Wilson expansion

The kernel is measured as a bounded operator between two inverse
weights. Recover the field below c by applying the two positive
powers of 1 + H on that band.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ}

theorem JointSpectrum.axis_nested (i : Fin 4) (h : b ≤ c) :
    S.axisMoment i c * S.cut b = S.axisMoment i b := by
  unfold axisMoment cut
  rw [← S.mul (momentum_bounded _ _) (energySymbol_bounded _)]
  congr 1
  funext p
  by_cases h' : p.1 ≤ b
  · simp [momentumSymbol,energySymbol,h',h'.trans h]
  simp [momentumSymbol,energySymbol,h']

theorem JointSpectrum.axis_cost (i : Fin 4) (h : 0 ≤ c) : ‖S.axisMoment i c‖ ≤ c := by
  apply S.cost (momentum_bounded _ _)
  intro p
  unfold momentumSymbol
  split
  next hp =>
    rw [Complex.norm_real]
    exact (component_future i p hp.1).trans hp.2
  rwa [norm_zero]

theorem JointSpectrum.cut_family : BandFamily S S.cut where
  left _ h := S.nested h
  right _ h := S.larger _ _ h
  motion _ _ := (S.U_cut _ _).symm

theorem JointSpectrum.axis_family (i : Fin 4) : BandFamily S (S.axisMoment i) where
  left _ h := (S.cut_comm (momentum_bounded _ _) _).symm.eq.trans (S.axis_nested i h)
  right _ h := S.axis_nested i h
  motion _ _ := S.borel_commute (momentum_bounded _ _) (translationWave_bounded _)

def JointSpectrum.powerCut : ℕ → ℝ → H →L[ℂ] H
  | 0 => S.cut
  | m+1 => fun c => (S.cut c + S.axisMoment 0 c) * powerCut m c

theorem JointSpectrum.power_family (m : ℕ) : BandFamily S (S.powerCut m) := by
  induction m with
  | zero => exact S.cut_family
  | succ m ih => exact (S.cut_family.add (S.axis_family 0)).mul ih

theorem JointSpectrum.power_cost (m : ℕ) (hc : 0 ≤ c) :
    ‖S.powerCut m c‖ ≤ (1+c)^m := by
  induction m with
  | zero => rw [pow_zero]; exact (S.cut_band _).contraction
  | succ m ih =>
    rw [powerCut,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_add_le _ _).trans (add_le_add (S.cut_band c).contraction (S.axis_cost 0 hc))) ih
      (norm_nonneg _) (by positivity))

#print axioms XuGap.JointSpectrum.axis_nested
#print axioms XuGap.JointSpectrum.axis_cost
#print axioms XuGap.JointSpectrum.cut_family
#print axioms XuGap.JointSpectrum.axis_family
#print axioms XuGap.JointSpectrum.power_family
#print axioms XuGap.JointSpectrum.power_cost

end XuGap
