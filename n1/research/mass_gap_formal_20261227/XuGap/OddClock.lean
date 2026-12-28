import XuGap.SliceSpectrum
import XuGap.LiftRecover
import XuGap.VacuumCut

/-!
# Unit time intervals and odd columns of the same joint measure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {r E : ℝ}

variable {j : ℕ} (b : SliceClock j)
theorem SliceClock.speed (t : ℝ) :
    HasDerivAt (b.group S) ((Complex.I • b.generator S) * b.group S t) t := by
  have h : HasDerivAt (b.group S) (Complex.I • b.generator S) (t-t) := by
    rw [sub_self]
    exact b.derivative S
  have g := ((h.scomp (h := fun s => s-t) t ((hasDerivAt_id' t).sub_const t)).mul_const (b.group S t))
  simpa only [Function.comp_def,one_smul,← b.add,sub_add_cancel] using g

theorem SliceClock.reverse_speed (t : ℝ) :
    HasDerivAt (fun s => b.group S (-s)) (b.group S (-t) * (-Complex.I • b.generator S)) t := by
  have g := (b.speed S (-t)).scomp t (hasDerivAt_id' t).neg
  have h : Commute (b.generator S) (b.group S (-t)) := S.borel_commute b.cost (b.phase_bounded _)
  simpa only [Function.comp_def,neg_smul,one_smul,smul_mul_assoc,h.eq,mul_smul_comm,mul_neg] using g

theorem SliceClock.norm (t : ℝ) : ‖b.group S t‖ ≤ 1 :=
  S.cost (b.phase_bounded t) 1 (fun _ => (timePhase_norm _ _).le)

theorem JointSpectrum.cut_star [CompleteSpace H] (E : ℝ) : IsSelfAdjoint (S.cut E) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  change ⟪y,ContinuousLinearMap.adjoint (S.cut E) x⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,(S.cut_band E).hermitian]

theorem JointSpectrum.clock_vacuum {Ω : H} (hg : S.cut 0 Ω = Ω) (e : GapScale) (t : ℝ) :
    (scaledClock e 0).group S t Ω = Ω := by
  have h := S.wave_ground hg e t 0
  rwa [S.slice_clock e 0 t 0,S.wave_origin,ContinuousLinearMap.mul_apply,
    S.cut_ground hg e.property.1.le] at h

def JointSpectrum.oddCuts [CompleteSpace H] {Ω : H} (hg : S.cut 0 Ω = Ω) (e : GapScale) :
    LiftCuts (S.cut e) Ω where
  piece := (S.rescale e).resolution.band
  initial := S.rescale_origin e
  norm := (S.rescale e).resolution.contract
  idem := S.nested le_rfl
  hermitian := S.cut_star _
  orth j hj := by
    rw [← S.rescale_origin e]
    ext x
    rw [ContinuousLinearMap.mul_apply,UnitResolution.diagonal,if_neg (Ne.symm hj)]
    rfl
  vacuum := S.cut_ground hg e.property.1.le
  generator j := (scaledClock e j).generator S
  unit j := (scaledClock e j).unit S
  U j := (scaledClock e j).group S
  start j := (scaledClock e j).origin S
  contract j := (scaledClock e j).norm S
  reduce j t := S.borel_commute (energySymbol_bounded _) ((scaledClock e j).phase_bounded t)
  positive j := (scaledClock e j).speed S
  negative := (scaledClock e 0).reverse_speed S
  commute t := S.borel_commute (scaledClock e 0).cost ((scaledClock e 0).phase_bounded t)
  fixed := S.clock_vacuum hg e

#print axioms XuGap.SliceClock.speed
#print axioms XuGap.SliceClock.reverse_speed
#print axioms XuGap.SliceClock.norm
#print axioms XuGap.JointSpectrum.cut_star
#print axioms XuGap.JointSpectrum.clock_vacuum

end XuGap
