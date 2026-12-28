import XuGap.MagneticNeutralEnergy947
import XuGap.MagneticNeutralPhysicalSlot947
import XuGap.MagneticSpinComponentEnergy947
namespace XuGap.MagneticNeutralPhysicalFloor947
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace
open XuGap.MagneticNeutralEnergy947 XuGap.MagneticNeutralPhysicalSlot947
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticCoverDescent947 XuGap.MagneticPhysicalEnergy947
open XuGap.MagneticPhysicalScalarSlices947 XuGap.MagneticMeasureBounds947 XuGap.MagneticLandauNormIdentity947
open XuGap.MagneticSpinComponentEnergy947

def neutralConstant (u:MagCoord→Spin) : Spin :=
  !₂[neutralMean u 0,neutralMean u 1,neutralMean u 2,neutralMean u 3]

theorem neutralConstant_slot (u:MagCoord→Spin) (k:Fin 4) :
    neutralConstant u k=neutralMean u k := by
  fin_cases k <;> rfl

theorem zero_flux_phase (i:Fin 4) (x:MagCoord) : phase 0 0 i x=1 := by
  fin_cases i <;> simp [phase]

/-- At zero flux, the same native spin gamma convention gives precisely
the sum of the four scalar-gradient energies by the proved integrated
Green and Clifford identities. -/
theorem neutral_dirac_energy (u:MagCoord→Spin) (hu:ContDiff ℝ 2 u)
    (hs:∀ k x,u (x+e k)=u x) :
    (∫ z,‖descend (D 0 0 0 1 u) z+descend (D 0 0 2 3 u) z‖^2 ∂(magMeasure.prod magMeasure)) =
      (∑ i:Fin 4,∫ z,‖descend (pD i u) z‖^2 ∂(magMeasure.prod magMeasure)) := by
  have hseam : ∀ k x,u (x+e k)=phase 0 0 k x • u x := by
    intro k x; rw [zero_flux_phase,one_smul,hs k x]
  rw [physical_dirac_energy 0 0 u hu hseam]
  have he (i j:Fin 4) (hij:i≠j) :
      (∫ z,‖descend (D 0 0 i j u) z‖^2 ∂(magMeasure.prod magMeasure)) =
        (∫ z,‖descend (pD i u) z‖^2 ∂(magMeasure.prod magMeasure))+
        (∫ z,‖descend (pD j u) z‖^2 ∂(magMeasure.prod magMeasure)) := by
    have hpoint (z:HaarRect) : descend (D 0 0 i j u) z=
      descend (neutralGammaD i u) z+descend (neutralGammaD j u) z := by
      exact neutral_D i j u _
    simp_rw [hpoint]
    exact neutral_pair_energy i j hij u hu hs
  rw [he 0 1 (by decide),he 2 3 (by decide),Fin.sum_univ_four]
  ring

/-- Actual neutral 4D continuum Dirac floor on the orthogonal
complement of the four constants, in the original physical Haar
measure and spin conventions, with no spectral/compactness premise. -/
theorem neutral_physical_floor (u:MagCoord→Spin) (hu:ContDiff ℝ 2 u)
    (hs:∀ k x,u (x+e k)=u x) :
    (2*Real.pi)^2*(∫ z,‖descend u z-neutralConstant u‖^2 ∂(magMeasure.prod magMeasure))≤
      ∫ z,‖descend (D 0 0 0 1 u) z+descend (D 0 0 2 3 u) z‖^2 ∂(magMeasure.prod magMeasure) := by
  have hseam : ∀ k x,u (x+e k)=phase 0 0 k x • u x := by
    intro k x; rw [zero_flux_phase,one_smul,hs k x]
  have hu' : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  let μ := magMeasure.prod magMeasure
  let M (k:Fin 4) := ∫ z,‖scalar u k z-neutralMean u k‖^2 ∂μ
  let E (i k:Fin 4) := ∫ z,‖scalarPartial u i k z‖^2 ∂μ
  have hm (k:Fin 4) : Integrable (fun z=>‖scalar u k z-neutralMean u k‖^2) μ :=
    (continuous_product_memLp 2 _ ((scalar_continuous u k hu.continuous (hs 1) (hs 3)).sub continuous_const)).integrable_norm_pow (by norm_num)
  have he (i k:Fin 4) : Integrable (fun z=>‖scalarPartial u i k z‖^2) μ :=
    (continuous_product_memLp 2 _ (scalarPartial_continuous u i k hu' (hs 1) (hs 3))).integrable_norm_pow (by norm_num)
  have hM : (∫ z,‖descend u z-neutralConstant u‖^2 ∂μ)=∑ k:Fin 4,M k := by
    simp_rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_four]
    have hp (k:Fin 4) (z:HaarRect) : (descend u z-neutralConstant u) k=scalar u k z-neutralMean u k := by
      change descend u z k-neutralConstant u k=_
      rw [neutralConstant_slot]; rfl
    simp_rw [hp]
    exact integral_four_add _ _ _ _ (hm 0) (hm 1) (hm 2) (hm 3)
  have hE (i:Fin 4) : (∫ z,‖descend (pD i u) z‖^2 ∂μ)=∑ k:Fin 4,E i k := by
    simp_rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_four]
    exact integral_four_add _ _ _ _ (he i 0) (he i 1) (he i 2) (he i 3)
  have h (k:Fin 4) : (2*Real.pi)^2*M k≤E 0 k+E 1 k+(E 2 k+E 3 k) := by
    have h := neutral_physical_slot_floor u k hu' hseam
    rw [integral_add (he 0 k) (he 1 k),integral_add (he 2 k) (he 3 k)] at h
    exact h
  rw [neutral_dirac_energy u hu hs,hM,Finset.mul_sum]
  change (∑ k:Fin 4,(2*Real.pi)^2*M k)≤∑ i:Fin 4,∫ z,‖descend (pD i u) z‖^2 ∂μ
  simp_rw [hE]
  calc
    _≤∑ k:Fin 4,(E 0 k+E 1 k+(E 2 k+E 3 k)):=Finset.sum_le_sum (fun k _=>h k)
    _=∑ i:Fin 4,∑ k:Fin 4,E i k := by
      simp only [Finset.sum_add_distrib,Fin.sum_univ_four]
      ring

end
end XuGap.MagneticNeutralPhysicalFloor947
#print axioms XuGap.MagneticNeutralPhysicalFloor947.neutralConstant_slot
#print axioms XuGap.MagneticNeutralPhysicalFloor947.zero_flux_phase
#print axioms XuGap.MagneticNeutralPhysicalFloor947.neutral_dirac_energy
#print axioms XuGap.MagneticNeutralPhysicalFloor947.neutral_physical_floor
