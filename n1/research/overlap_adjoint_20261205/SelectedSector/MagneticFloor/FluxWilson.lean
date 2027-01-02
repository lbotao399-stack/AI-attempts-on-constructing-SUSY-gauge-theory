import SelectedSector.FluxKinetic

/-! Even and odd parts of the flat magnetic Wilson operator.
Follow ActualU2FlatKinetic with the periodic frame. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

theorem fluxEven_commute_fluxKinetic : Commute (fluxEven n) (fluxKinetic n) := by
  let W:=fluxFrame n
  unfold fluxEven fluxKinetic
  change (-1+∑ i,W.lap i)*(∑ j,W.gamma j*W.diff j)=(∑ j,W.gamma j*W.diff j)*(-1+∑ i,W.lap i)
  simp only [add_mul,mul_add,neg_mul,mul_neg,one_mul,mul_one,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact ((W.spin_lap i j).symm.mul_right (flux_lap_diff_commute j i)).eq

theorem flux_X_parts : (fluxFrame n).H0=fluxEven n+fluxKinetic n := by
  unfold WilsonFrame.H0 WilsonFrame.inc fluxEven fluxKinetic
  change -1 + ∑ i,((fluxFrame n).lap i+(fluxFrame n).gamma i*(fluxFrame n).diff i)=_
  rw [Finset.sum_add_distrib,add_assoc]

theorem flux_X_normal : Commute ((fluxFrame n).H0) (star ((fluxFrame n).H0)) := by
  rw [flux_X_parts,star_add,fluxEven_star,fluxKinetic_star]
  unfold Commute SemiconjBy
  simp only [add_mul,mul_add,mul_neg,neg_mul,neg_neg]
  rw [fluxEven_commute_fluxKinetic.eq]
  abel


theorem flux_identity_density (β : ℝ) : 0 < Magnetic.gaugeDensity β (identityConfig n) := by
  have he : Magnetic.lift (identityConfig n) = identityConfig (2*n) := by
    funext l
    simp [Magnetic.lift,identityConfig]
  unfold Magnetic.gaugeDensity
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun μ _ => Finset.prod_pos fun ν _ => ?_
  split
  · have hp : plaquette (identityConfig (2*n)) (Magnetic.embed x) μ ν = (1 : Mat2) := by
      unfold plaquette identityConfig
      change (1:Mat2)*1*star 1*star 1=1
      simp
    rw [he,hp,plaquetteWeight]
    exact mul_pos (Real.exp_pos _) collar_identity_positive
  · exact zero_lt_one

#print axioms XuGap.SelectedSector.fluxEven_commute_fluxKinetic
#print axioms XuGap.SelectedSector.flux_X_parts
#print axioms XuGap.SelectedSector.flux_X_normal
#print axioms XuGap.SelectedSector.flux_identity_density
end XuGap.SelectedSector
