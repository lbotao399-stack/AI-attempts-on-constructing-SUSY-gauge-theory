import TargetDistinctPairContacts.Total

/-! Direct control by the second coefficient, with no volume term. The hard neighborhood contains coincident distinct charge pairs. -/

namespace TargetDistinctPairContacts
open YM.CF Filter
open Paper hiding factors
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
open TargetLocalPairMass
variable (β : ℝ) (hc : IsCutoff c)
variable {a d h : ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
def localQ (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (d h : ℝ) : ℝ :=
  windowSum (N := N) β hc (hard d h a)

theorem nonnegative (N : ℕ+) (a d h : ℝ) : 0 ≤ localQ N a β hc d h := by
  apply window_nonneg
  intro x y
  unfold hard
  split <;> norm_num

theorem le_second (N : ℕ+) (a d h : ℝ) :
    localQ N a β hc d h ≤ ‖actualCenterSecond N β c‖ := by
  apply dominated
  intro x y
  unfold hard
  split <;> norm_num

theorem deficit_mask (N : ℕ+) (a : ℝ) (hd : 0 < d) (hh : 0 < h) :
    ‖actualCenterSecond N β c‖ - windowSum (N := N) β hc (soft hd hh a) =
      (actualShiftSecond N β c).re - (literal N a β c hc (mask hd hh)).re := by
  rw [pullback β hc]
  apply deficit
  intro x
  simp [soft,mask_diagonal]

theorem local_gap (N : ℕ+) (a : ℝ) (hd : 0 < d) (hh : 0 < h) :
    ‖actualCenterSecond N β c‖ - localQ N a β hc d h ≤
      (actualShiftSecond N β c).re -
        (literal N a β c hc (mask hd (show 0 < h/13 by positivity))).re := by
  rw [← deficit_mask β hc]
  apply sub_le_sub_left
  have r := window_mono (N := N) β hc _ (hard_outer hd (show 0 < h/13 by positivity) a)
  rw [show 13*(h/13)=h by ring] at r
  exact r

end
end TargetDistinctPairContacts

#print axioms TargetDistinctPairContacts.localQ
#print axioms TargetDistinctPairContacts.nonnegative
#print axioms TargetDistinctPairContacts.le_second
#print axioms TargetDistinctPairContacts.deficit_mask
#print axioms TargetDistinctPairContacts.local_gap
