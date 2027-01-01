import B7ActualOldOriginalPEmbeddedPlaquetteSign432
import B7ActualOldVacuumGaugeWeightConj432

/-! Direct original magnetic gauge-density client. Fundamental center sign
retained and same actual collar, no alternate scalar. Source-only target. -/
noncomputable section
namespace B7ActualOldOriginalP
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01
open B7ActualOldVacuumTwoCut B7ActualOldVacuumGaugeGram
open scoped Matrix BigOperators
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem originalSeamLink_moved (U:Config (2*P))(x:Site (2*P))(μ:Fin 4):
    Magnetic.seamLink (movedSeam P hP Magnetic.omega U) x μ=
      cutGaugeSeam P hP Magnetic.omega U x*Magnetic.seamLink U x μ*
        (cutGaugeSeam P hP Magnetic.omega U (advance x μ))⁻¹:=by
  exact seamLinkOf_moved P hP Magnetic.omega U (x,μ)

theorem originalPhysicalPlaquette_moved (U:Config (2*P))(x:Site (2*P))(μ ν:Fin 4):
    physicalPlaquette (movedSeam P hP Magnetic.omega U) x μ ν =
      cutGaugeSeam P hP Magnetic.omega U x*physicalPlaquette U x μ ν*
        (cutGaugeSeam P hP Magnetic.omega U x)⁻¹:=by
  simp only [physicalPlaquette,originalSeamLink_moved,mul_inv_rev,inv_inv]
  rw [advance_comm x μ ν]
  group

theorem originalEmbeddedPlaquette_moved (U:Config (2*P))(x:Site (2*P))(μ ν:Fin 4)(h:μ≠ν):
    plaquette (Magnetic.lift (movedSeam P hP Magnetic.omega U)) (Magnetic.embed x) μ ν=
      fundamental (cutGaugeSeam P hP Magnetic.omega U x)*
        plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν*
      fundamental ((cutGaugeSeam P hP Magnetic.omega U x)⁻¹):=by
  rw [actual_embedded_plaquette_eq (movedSeam P hP Magnetic.omega U) x μ ν h,
    actual_embedded_plaquette_eq U x μ ν h,
    originalPhysicalPlaquette_moved P hP]
  simp [fund_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem originalEmbeddedPlaquetteWeight_moved (β:ℝ)(U:Config (2*P))
    (x:Site (2*P))(μ ν:Fin 4)(h:μ≠ν):
    plaquetteWeight β (plaquette (Magnetic.lift (movedSeam P hP Magnetic.omega U)) (Magnetic.embed x) μ ν)=
      plaquetteWeight β (plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν):=by
  rw [originalEmbeddedPlaquette_moved P hP U x μ ν h,←plaquette_group_matrix,
    ←fund_mul,←fund_mul,actual_plaquetteWeight_conj]

theorem originalMagneticGaugeDensity_moved (β:ℝ)(U:Config (2*P)):
    Magnetic.gaugeDensity β (movedSeam P hP Magnetic.omega U)=Magnetic.gaugeDensity β U:=by
  unfold Magnetic.gaugeDensity
  apply Finset.prod_congr rfl
  intro x hx
  apply Finset.prod_congr rfl
  intro μ hμ
  apply Finset.prod_congr rfl
  intro ν hν
  by_cases h:μ<ν
  · simp only [if_pos h]
    exact originalEmbeddedPlaquetteWeight_moved P hP β U x μ ν h.ne
  · simp [h]

end B7ActualOldOriginalP
