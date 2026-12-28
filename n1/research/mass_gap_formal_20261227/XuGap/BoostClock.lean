import XuGap.LiftRecover
import XuGap.SliceMove

/-!
# The interval clocks of a rescaled physical field

One lift uses the unit band of the rescaled energy and the entire
list of outgoing bands. Both clocks are from the joint spectrum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) {Ω : H}

variable {j : ℕ} (b : SliceClock j)

omit [CompleteSpace H] in
theorem SliceClock.contract (t : ℝ) : ‖b.group S t‖ ≤ 1 :=
  S.cost (b.phase_bounded _) _ fun _ => (timePhase_norm _ _).le

theorem SliceClock.positive (t : ℝ) :
    HasDerivAt (b.group S) ((Complex.I • b.generator S) * b.group S t) t := by
  have h := (b.derivative S).mul_const (b.group S t)
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,← b.add,add_comm t] using h

theorem SliceClock.negative (t : ℝ) :
    HasDerivAt (fun s => b.group S (-s)) (b.group S (-t) * (-Complex.I • b.generator S)) t := by
  have hd : HasDerivAt (b.group S) (Complex.I • b.generator S) (-(0:ℝ)) := by
    rw [neg_zero]
    exact b.derivative S
  have h := (hd.scomp 0 (hasDerivAt_id' (0:ℝ)).neg).const_mul (b.group S (-t))
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [Function.comp_apply,zero_add,add_zero,neg_zero,neg_smul,one_smul,← b.add,neg_add_rev,add_comm t] using h

def JointSpectrum.boostCuts (hg : S.cut 0 Ω = Ω) (e : GapScale) :
    LiftCuts (S.cut e) Ω where
  piece j := S.sliceWave e j 0 0
  initial := S.wave_origin e
  norm j := S.slice_contract e j 0 0
  idem := ContinuousLinearMap.ext (S.cut_band e).idem
  hermitian := by
    change ContinuousLinearMap.adjoint (S.cut e) = S.cut e
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left,(S.cut_band _).hermitian]
  orth j hj := (S.left_unit e j 0 0).trans (if_neg hj)
  vacuum := (congrArg (fun T : H →L[ℂ] H => T Ω) (S.wave_origin e).symm).trans
    (S.wave_ground hg e 0 0)
  generator j := (scaledClock e j).generator S
  unit j := (scaledClock e j).unit S
  U j := (scaledClock e j).group S
  start j := (scaledClock e j).origin S
  contract j := (scaledClock e j).contract S
  reduce j t := S.borel_commute (energySymbol_bounded _) ((scaledClock e j).phase_bounded _)
  positive j := (scaledClock e j).positive S
  negative := (scaledClock e 0).negative S
  commute t := S.borel_commute (scaledClock e 0).cost ((scaledClock e 0).phase_bounded _)
  fixed t := by
    have h := S.wave_ground hg e t 0
    rw [S.slice_clock,ContinuousLinearMap.mul_apply,S.wave_ground hg] at h
    exact h

#print axioms XuGap.SliceClock.contract
#print axioms XuGap.SliceClock.positive
#print axioms XuGap.SliceClock.negative

end XuGap
