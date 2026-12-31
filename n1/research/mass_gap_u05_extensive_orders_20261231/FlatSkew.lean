import LinkVolume.Gram
import LinkVolume.InverseBinomial

/-! The skew part of the overlap at the four-AP identity, with the exact scale needed for the inverse estimate. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical

theorem flat_skew :
    let U := identityConfig n
    kinetic n * binMatrix (slack (wilsonH U)) =
      (16:ℂ) • (overlap U - star (overlap U)) := by
  intro U
  let X := wilsonX U
  let H := wilsonH U
  let Z := slack H
  let B := binMatrix Z
  have h : gaugeDensity 0 U ≠ 0 := (identity_gauge_positive 0).ne'
  have z : ‖Z‖ < 1 := (actual_slack_admitted 0 U h).trans_lt (by norm_num)
  have hs : star H = H := actual_wilson_hermitian U
  have hb : star B = B := binMatrix_selfadjoint Z z (by
    unfold Z slack
    rw [star_sub,star_one,star_smul,star_pow,hs,show star (1/256:ℂ)=1/256 by norm_num])
  have hc : Commute (star X) B := XuGap.ActualU2AdmittedSkew.binMatrix_commute_of Z (star X) z (by
    have hq : H^2 = star X * X := by rw [pow_two]; exact (actualWilsonFrame U).H_square
    have hn : Commute X (star X) := flat_X_normal
    unfold Z slack
    rw [hq]
    exact (Commute.one_right _).sub_right (((Commute.refl _).mul_right hn.symm).smul_right _))
  have hd : overlap U = (1/2:ℂ) • (1+(1/16:ℂ) • (X*B)) := by
    change (1/2:ℂ) • (1+chir*((1/16:ℂ) • H*B)) = _
    rw [← mul_assoc,mul_smul_comm,show chir*H=X by
      change chir*(chir*X)=X
      rw [← mul_assoc,actual_chir_sq,one_mul],smul_mul_assoc]
  have hx : X-star X = (2:ℂ) • kinetic n := by
    dsimp [X,U]
    rw [flat_X_parts,star_add,WilsonEven_star,kinetic_star]
    module
  change kinetic n * B = _
  rw [hd,star_smul,star_add,star_one,star_smul,star_mul,hb,
    show star (1/2:ℂ)=1/2 by norm_num,show star (1/16:ℂ)=1/16 by norm_num,
    ← hc.eq,← smul_sub,add_sub_add_left_eq_sub,← smul_sub,← sub_mul,hx,smul_mul_assoc]
  module

#print axioms LinkVolume.flat_skew

end LinkVolume
end
