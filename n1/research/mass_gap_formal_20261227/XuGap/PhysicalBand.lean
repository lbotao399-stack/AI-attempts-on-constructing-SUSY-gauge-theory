import XuGap.Transport
import XuGap.CellPairs
import XuGap.TransferBand

/-!
# The actual two-sided translation band of a bounded observable

Every observable on the vacuum Hilbert space has this band.
Neither the scalar expectation nor the observable must be small.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {E r : ℝ} (S : JointSpectrum H) (Y : H →L[ℂ] H)

def JointSpectrum.bandWave (E : ℝ) (x : Momentum) := S.move x * S.cut E

theorem JointSpectrum.bandWave_norm (E : ℝ) (x : Momentum) : ‖S.bandWave E x‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (S.move_contract _)).trans (S.cut_band E).contraction)

theorem JointSpectrum.bandWave_change (he : 0 ≤ E) (x y : Momentum) :
    ‖S.bandWave E x - S.bandWave E y‖ ≤ 4 * E * ‖x-y‖ := by
  have e (z) : S.bandWave E z =
      S.read (fun p => offsetPhase (jointVector p) z * energySymbol E p) := by
    have h (p) := scaled_phase 1 p z
    simp only [one_smul] at h
    simp_rw [h]
    exact (S.mul (translationWave_bounded _) (energySymbol_bounded _)).symm
  have h (z) : BoundedSymbol (fun p => offsetPhase (jointVector p) z * energySymbol E p) := by
    have t (p) := scaled_phase 1 p z
    simp only [one_smul] at t
    simp_rw [t]
    exact (translationWave_bounded _).product (energySymbol_bounded _)
  rw [e,e,← S.sub (h x) (h y)]
  apply S.future_cost ((h _).diff (h _)) (by positivity)
  intro p hp
  by_cases hn : p.1 ≤ E
  · have ht := mesh_ball hp hn
    rw [Metric.mem_closedBall,dist_zero_right] at ht
    have hh (u : Momentum) : offsetPhase (jointVector p) u = offsetPhase u (jointVector p) := by
      rw [offsetPhase,offsetPhase,real_inner_comm]
    rw [energySymbol,if_pos hn,mul_one,mul_one,hh x,hh y]
    refine (offsetPhase_change _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [jointVector_norm p]
  · simp only [energySymbol,if_neg hn,mul_zero,sub_self,norm_zero]
    positivity

theorem JointSpectrum.bandWave_cont (he : 0 ≤ E) : Continuous (S.bandWave E) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => S.bandWave_change he y x) ?_
  have hc : Continuous (fun y => 4 * E * ‖y-x‖) := by fun_prop
  simpa using hc.tendsto x

def JointSpectrum.moving (E r : ℝ) (x : Momentum) :=
  S.transport (r • x) (compressed (S.cut E) Y)

theorem JointSpectrum.moving_eq (E r : ℝ) (x : Momentum) :
    S.moving Y E r x = S.bandWave E (r • x) * Y * S.bandWave E (r • (-x)) := by
  have h : Commute (S.move (-(r • x))) (S.cut E) := S.U_cut _ _
  simp only [JointSpectrum.moving,S.transport_apply,compressed,JointSpectrum.bandWave,
    smul_neg,mul_assoc,h.eq]

theorem JointSpectrum.moving_regular (he : 0 ≤ E) (r : ℝ) : RegularBand (S.moving Y E r) := by
  refine ⟨?_,_,fun x => S.transport_bound (r • x) (compressed (S.cut E) Y)⟩
  simp_rw [show S.moving Y E r =
    fun x => S.bandWave E (r • x) * Y * S.bandWave E (r • (-x)) from funext (S.moving_eq Y E r)]
  have h := S.bandWave_cont he
  exact ((h.comp (continuous_const.smul continuous_id)).mul continuous_const).mul
    (h.comp (continuous_const.smul continuous_neg))

def BandGrid.transfer (b : BandGrid E) (he : 0 ≤ E) (hr : 0 ≤ r) :
    TransferBand (r*E) (S.moving Y E r) where
  waves := b.waves S Y r
  size := b.radius S Y he hr
  M := ‖Y‖
  bounded := b.contract S Y r
  limit x := by
    simp_rw [b.expand,S.moving_eq]
    exact ((b.limit S _).mul_const Y).mul (b.limit S _)
  shift x := S.transport (r • x)
  norm x := S.transport_norm _
  cov x y := by rw [JointSpectrum.moving,JointSpectrum.moving,smul_add,S.transport_add]

theorem JointSpectrum.transfers (he : 0 ≤ E) (hr : 0 ≤ r) :
    Nonempty (TransferBand (r*E) (S.moving Y E r)) := by
  obtain ⟨b⟩ := band_grid he
  exact ⟨b.transfer S Y he hr⟩

#print axioms XuGap.JointSpectrum.bandWave_norm
#print axioms XuGap.JointSpectrum.bandWave_change
#print axioms XuGap.JointSpectrum.bandWave_cont
#print axioms XuGap.JointSpectrum.moving_eq
#print axioms XuGap.JointSpectrum.moving_regular
#print axioms XuGap.JointSpectrum.transfers

end XuGap
