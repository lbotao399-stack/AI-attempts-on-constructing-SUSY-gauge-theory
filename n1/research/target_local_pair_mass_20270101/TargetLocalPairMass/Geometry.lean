import TargetLocalPairMass.Costs

/-! A sharp torus neighborhood and the pullback of the finite smooth-test mask. -/

namespace TargetLocalPairMass
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
open TargetBilinearContacts
variable {a d h : ℝ} (β : ℝ) (hc : IsCutoff c)
def hard (d h a : ℝ) (x y : Paper.Lattice N) : ℝ := by
  classical
  exact if near d h (position a x) (position a y) then 1 else 0

def soft (hd : 0 < d) (hh : 0 < h) (a : ℝ) (x y : Paper.Lattice N) : ℝ :=
  (mask hd hh (position a x) (position a y)).re

theorem soft_range (hd : 0 < d) (hh : 0 < h) (a : ℝ) (x y : Paper.Lattice N) :
    0 ≤ soft hd hh a x y ∧ soft hd hh a x y ≤ 1 := by
  obtain ⟨p,q⟩ := mask_range hd hh (position a x) (position a y)
  exact ⟨(Complex.le_def.mp p).1,(Complex.le_def.mp q).1⟩

theorem hard_inner (hd : 0 < d) (hh : 0 < h) (a : ℝ) (x y : Paper.Lattice N) :
    hard d h a x y ≤ soft hd hh a x y := by
  unfold hard
  split
  next k => rw [soft,mask_inner hd hh k,Complex.one_re]
  next => exact (soft_range hd hh a x y).1

theorem hard_outer (hd : 0 < d) (hh : 0 < h) (a : ℝ) (x y : Paper.Lattice N) :
    soft hd hh a x y ≤ hard d (13*h) a x y := by
  unfold hard
  split
  next => exact (soft_range hd hh a x y).2
  next k => rw [soft,mask_outer hd hh k,Complex.zero_re]

theorem pullback (N : ℕ+) (hd : 0 < d) (hh : 0 < h) (a : ℝ) :
    (literal N a β c hc (mask hd hh)).re =
      shiftedWindow (N := N) β hc (soft hd hh a) := by
  have e (x y : Space) : (mask hd hh x y).im = 0 :=
    (Complex.nonneg_iff.mp (mask_range hd hh x y).1).2.symm
  rw [literal,show (1/8 : ℂ) = ((1/8 : ℝ) : ℂ) by push_cast; rfl,Complex.re_ofReal_mul]
  simp only [shiftedWindow,Complex.re_sum,Complex.mul_re,e,zero_mul,sub_zero,soft]

end
end TargetLocalPairMass

#print axioms TargetLocalPairMass.hard
#print axioms TargetLocalPairMass.soft
#print axioms TargetLocalPairMass.soft_range
#print axioms TargetLocalPairMass.hard_inner
#print axioms TargetLocalPairMass.hard_outer
#print axioms TargetLocalPairMass.pullback
