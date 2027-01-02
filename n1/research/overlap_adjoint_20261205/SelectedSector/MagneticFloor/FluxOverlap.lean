import SelectedSector.FluxKernel
import SelectedSector.FluxWilson

/-! The normal-operator argument of ActualU2FlatInvertibility at the
flat magnetic field. The unitary polarity is that of the flux ensemble. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

open ActualU2FlatInvertibility ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU1AdmittedPolarityU01

theorem flux_normal (β:ℝ) (U:Config n) (h:Magnetic.gaugeDensity β U≠0) :
    star (Magnetic.overlap U)*Magnetic.overlap U=Magnetic.overlap U*star (Magnetic.overlap U) := by
  unfold Magnetic.overlap
  rw [star_smul,star_add,star_one,star_mul,actual_chir_star,(Recon.Flux.fluxUnitary n β U h).1]
  rw [show star (1/2:ℂ)=1/2 by norm_num]
  simp only [mul_smul_comm,smul_mul_assoc,smul_smul,mul_add,add_mul,one_mul,mul_one]
  simp only [mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,mul_one,
    (Recon.Flux.fluxUnitary n β U h).2]
  rw [←mul_assoc (polarity (Magnetic.wilsonH U)) (polarity (Magnetic.wilsonH U)) chir,(Recon.Flux.fluxUnitary n β U h).2,one_mul,actual_chir_sq]
  simp only [add_comm, add_left_comm, add_assoc]

theorem flux_overlap_unit (g : Geometry) : IsUnit (Magnetic.overlap (identityConfig g.n)) := by
  let β : ℝ := 0
  let U:=identityConfig g.n
  let X:=(fluxFrame g.n).H0
  let H:=Magnetic.wilsonH U
  let Z:=slack H
  let B:=binMatrix Z
  have hg : Magnetic.gaugeDensity β U≠0 := (flux_identity_density β).ne'
  have hz : ‖Z‖<1 := (slack_bound hg).trans_lt (by norm_num)
  have hH : H^2=star X*X := by
    rw [pow_two]
    exact (LatticeDag.Periodic.frame U).H_square
  have hZ : star Z=Z := by
    unfold Z slack
    have hHs : star H=H := (LatticeDag.Periodic.frame U).H_star
    rw [star_sub,star_one,star_smul,star_pow,hHs,show star (1/256:ℂ)=1/256 by norm_num]
  have hBs : star B=B := binMatrix_selfadjoint Z hz hZ
  have hBu : IsUnit B := binMatrix_unit Z hz
  have hnorm : Commute X (star X) := flux_X_normal
  have hXs : Commute (star X) B := binMatrix_commute_of Z (star X) hz (by
    dsimp [Z,slack]
    rw [hH]
    exact (Commute.one_right _).sub_right (((Commute.refl _).mul_right hnorm.symm).smul_right _))
  have hD : Magnetic.overlap U=(1/2:ℂ) • (1+(1/16:ℂ) • (X*B)) := by
    unfold Magnetic.overlap polarity
    change (1/2:ℂ) • (1+chir*((1/16:ℂ) • H*B))=_
    rw [←mul_assoc,mul_smul_comm,show chir*H=X by change chir*(chir*X)=X; rw [←mul_assoc,actual_chir_sq,one_mul],smul_mul_assoc]
  have ha : X-star X=(2:ℂ) • fluxKinetic g.n := by
    unfold X
    rw [flux_X_parts,star_add,fluxEven_star,fluxKinetic_star]
    module
  have hdiff : Magnetic.overlap U-star (Magnetic.overlap U)=((1/16:ℂ) • (1:Op g.n))*fluxKinetic g.n*B := by
    rw [hD,star_smul,star_add,star_one,star_smul,star_mul,hBs,show star (1/2:ℂ)=1/2 by norm_num,
      show star (1/16:ℂ)=1/16 by norm_num,←hXs.eq,←smul_sub,add_sub_add_left_eq_sub,←smul_sub,←sub_mul,ha]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul]
    module
  have hu : IsUnit (Magnetic.overlap U-star (Magnetic.overlap U)) := by
    rw [hdiff]
    exact ((matrix_scalar_unit (1/16) (by norm_num)).mul (fluxKinetic_unit g)).mul hBu
  exact normal_unit_of_difference _ (flux_normal β U hg) hu

#print axioms XuGap.SelectedSector.flux_normal
#print axioms XuGap.SelectedSector.flux_overlap_unit
end XuGap.SelectedSector
