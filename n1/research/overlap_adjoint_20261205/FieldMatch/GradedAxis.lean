import EdgeAxis

/-! # Spacelike exchange with the fermionic phase on the reversed order -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)
    {m : Motion s} {η : ℂ}
open Continuum (basis)

def gradedOrder (η : ℂ) (X Y : Ops J.resolution.smooth) :=
  byOrder (edgeOrder hc hd X Y) (fun z => η • edgeReverse hc hd X Y z)

def gradedExchange (m : Motion s) (η : ℂ) (r : ℝ) (X Y : Ops J.resolution.smooth) : Prop :=
  ∀ t : ℝ, |t| < r → translateOp m (t • basis 0) X * Y =
    η • (Y * translateOp m (t • basis 0) X)

theorem graded_axis (ht : heatTime m J) (X Y : Ops J.resolution.smooth)
    (t : ℝ) (h : translateOp m (t • basis 0) X * Y = η • (Y * translateOp m (t • basis 0) X)) :
    edgeOrder hc hd X Y (↑t * Complex.I) = η • edgeReverse hc hd X Y (↑t * Complex.I) := by
  let x := t • basis 0
  have hw : edgeWave J (↑t * Complex.I) = m.U x := (edgeWave_axis J t).trans (ht t).symm
  have hn : edgeWave J (-(↑t * Complex.I)) = m.U (-x) := by
    simpa only [Complex.ofReal_neg,neg_mul,neg_smul,x] using
      (edgeWave_axis J (-t)).trans (ht (-t)).symm
  have he : edgeEnd J d (↑t * Complex.I) * s.P d = m.U x * s.P d := by
    rw [← hc d hd.le,edgeEnd_axis J hd,ht]
  have hp : s.P d * edgeEnd J d (↑t * Complex.I) = m.U x * s.P d := by
    refine Eq.trans ?_ he
    rw [← hc d hd.le]
    exact (J.cut_comm (edgeEndPhase_bounded hd.le _) _).symm.eq
  ext v
  have hv : s.cut.core hd.le (edgeEnd J d (↑t * Complex.I) v) =
      m.move x (s.cut.core hd.le v) := Subtype.ext (DFunLike.congr_fun hp v)
  rw [ContinuousLinearMap.smul_apply,edgeReverse,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    edgeOrder_apply hc hd hw,edgeOrder_apply hc hd hn,hv,← ContinuousLinearMap.mul_apply,
    he, ← (ambient_reduce m hd.le x).eq,ContinuousLinearMap.mul_apply]
  let a := s.cut.core hd.le v
  have k := congrArg (fun Z : Ops J.resolution.smooth => (Z.act a : H)) h
  change m.U (-x) (X.act (m.move x (Y.act a)) : H) =
    η • (Y.act (m.move (-x) (X.act (m.move x a))) : H) at k
  rw [← map_smul,← map_smul,← k,← ContinuousLinearMap.mul_apply (m.U x),← m.add,add_neg_cancel,m.zero,
    ContinuousLinearMap.one_apply]

theorem graded_local (ht : heatTime m J) (hG : IsTranslationGenerator J 0 G)
    (h : gradedExchange m η r X Y) (hz : ‖z‖ < r) :
    DifferentiableAt ℂ (gradedOrder hc hd η X Y) z := by
  refine byOrder_differentiable (edgeOrder_deriv hc hd hG X Y) ?_ ?_ hz
  · intro w hw
    obtain ⟨u,hu⟩ := edgeReverse_deriv hc hd hG X Y w hw
    exact ⟨_,hu.const_smul η⟩
  intro w hw hw'
  have a : (w.im:ℂ) * Complex.I = w := by apply Complex.ext <;> simp [hw]
  rw [← a]
  exact graded_axis hc hd ht X Y _ (h _ ((Complex.abs_im_le_norm w).trans_lt hw'))

theorem graded_nonneg (η : ℂ) (X Y : Ops J.resolution.smooth) (hz : 0 ≤ z.re) :
    gradedOrder hc hd η X Y z = edgeProduct hc hd X Y z := by
  rw [gradedOrder,edgeProduct,byOrder,byOrder,if_pos hz,if_pos hz]

theorem graded_norm (hη : ‖η‖ = 1) (X Y X' Y' : Ops J.resolution.smooth) (z : ℂ) :
    ‖gradedOrder hc hd η X Y z - gradedOrder hc hd η X' Y' z‖ =
      ‖edgeProduct hc hd X Y z - edgeProduct hc hd X' Y' z‖ := by
  unfold gradedOrder edgeProduct byOrder
  split_ifs
  · rfl
  rw [← smul_sub,norm_smul,hη,one_mul]

#print axioms XuGap.EnergyUnits.graded_axis
#print axioms XuGap.EnergyUnits.graded_local
#print axioms XuGap.EnergyUnits.graded_nonneg
#print axioms XuGap.EnergyUnits.graded_norm

end EnergyUnits
end XuGap
