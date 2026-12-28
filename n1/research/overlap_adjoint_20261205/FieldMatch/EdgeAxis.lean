import EdgeOrder
import HeatColumn

/-! # Exchange at imaginary separation from the actual spacelike commutator -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

open Continuum (basis)
variable {m : Motion s}

omit [CompleteSpace H] in
theorem edgeWave_axis (J : JointSpectrum H) (t : ℝ) :
    edgeWave J (↑t * Complex.I) = J.U (-t,0) := by
  have h : 0 ≤ ((t:ℂ)*Complex.I).re := by simp
  apply J.congr (edgePhase_bounded h) (translationWave_bounded _)
  intro p hp
  have a : 0 ≤ p.1 := (norm_nonneg _).trans hp
  simp [edgePhase,translationWave,timePhase,max_eq_left a]
  ring_nf

omit [CompleteSpace H] in
theorem edgeEnd_axis (J : JointSpectrum H) (hd : 0 < d) (t : ℝ) :
    edgeEnd J d (↑t * Complex.I) * J.cut d = J.U (-t,0) * J.cut d := by
  rw [← edgeWave_axis]
  have h : 0 ≤ ((t:ℂ)*Complex.I).re := by simp
  unfold edgeEnd edgeWave JointSpectrum.cut
  rw [← J.mul (edgeEndPhase_bounded hd.le _) (energySymbol_bounded _),
    ← J.mul (edgePhase_bounded h) (energySymbol_bounded _)]
  apply congrArg J.read
  funext p
  by_cases hp : p.1 ≤ d <;> simp [energySymbol,edgeEndPhase,edgePhase,firstMoment,hp]

theorem edgeOrder_apply {x : Spacetime} (h : edgeWave J z = m.U x)
    (X Y : Ops J.resolution.smooth) (v : H) :
    edgeOrder hc hd X Y z v =
      s.P d (X.act (m.move x (Y.act (s.cut.core hd.le v))) : H) := by
  apply ext_inner_left ℂ
  intro u
  unfold edgeOrder
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.mul_apply, h, edgeColumn_apply, edgeColumn_apply,
    ← s.cut.hermitian d hd.le]
  have t := X.dagger.pair
  rw [Ops.involution] at t
  exact t (s.cut.core hd.le u) (m.move x (Y.act (s.cut.core hd.le v)))

theorem edgeOrder_swap (ht : heatTime m J) (X Y : Ops J.resolution.smooth)
    (t : ℝ) (h : translateOp m (t • basis 0) X * Y = Y * translateOp m (t • basis 0) X) :
    edgeOrder hc hd X Y (↑t * Complex.I) = edgeReverse hc hd X Y (↑t * Complex.I) := by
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
  rw [edgeReverse,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    edgeOrder_apply hc hd hw,edgeOrder_apply hc hd hn,hv,← ContinuousLinearMap.mul_apply,
    he, ← (ambient_reduce m hd.le x).eq,ContinuousLinearMap.mul_apply]
  let a := s.cut.core hd.le v
  have k := congrArg (fun Z : Ops J.resolution.smooth => (Z.act a : H)) h
  change m.U (-x) (X.act (m.move x (Y.act a)) : H) =
    (Y.act (m.move (-x) (X.act (m.move x a))) : H) at k
  rw [← k,← ContinuousLinearMap.mul_apply (m.U x),← m.add,add_neg_cancel,m.zero,
    ContinuousLinearMap.one_apply]

theorem edgeProduct_local (ht : heatTime m J) (hG : IsTranslationGenerator J 0 G)
    (X Y : Ops J.resolution.smooth)
    (comm : ∀ t : ℝ, |t| < r →
      translateOp m (t • basis 0) X * Y = Y * translateOp m (t • basis 0) X)
    (hz : ‖z‖ < r) :
    DifferentiableAt ℂ (edgeProduct hc hd X Y) z := by
  refine edgeProduct_diff hc hd hG X Y ?_ hz
  intro w h0 hw
  have h : (w.im:ℂ) * Complex.I = w := by
    apply Complex.ext <;> simp [h0]
  rw [← h]
  exact edgeOrder_swap hc hd ht X Y _ (comm _ ((Complex.abs_im_le_norm w).trans_lt hw))

#print axioms XuGap.EnergyUnits.edgeWave_axis
#print axioms XuGap.EnergyUnits.edgeEnd_axis
#print axioms XuGap.EnergyUnits.edgeOrder_apply
#print axioms XuGap.EnergyUnits.edgeOrder_swap
#print axioms XuGap.EnergyUnits.edgeProduct_local

end EnergyUnits
end XuGap
