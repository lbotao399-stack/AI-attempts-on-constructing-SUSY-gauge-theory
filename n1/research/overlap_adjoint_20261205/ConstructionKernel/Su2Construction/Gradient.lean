import Su2Construction.FreeSpectrum

/-! The free gradient bound uses every mode, without choosing momenta
or discarding any of the spin seams. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

open scoped ComplexOrder
open ActualU1WilsonGapAlgebraU01 ActualU1WilsonFrameU01

variable {n : ℕ} [NeZero n]

theorem free_factors :
    let H := wilsonH (1:Config n)
    let R := H * polarity H
    let V := chir * polarity H
    star V * V = 1 ∧ star R = R ∧ R * V = wilsonX 1 ∧ V * R = wilsonX 1 := by
  let H := wilsonH (1:Config n)
  have h : gaugeDensity 0 (1:Config n) ≠ 0 := (ActualU2GaugeMass.identity_gauge_positive 0).ne'
  have hs : star (H * polarity H) = H * polarity H := by
    have e : star (H * polarity H - 1) = H * polarity H - 1 := free_modulus.1.1
    rw [star_sub,star_one,sub_left_inj] at e
    exact e
  have hc : Commute (chir (n := n)) (H * polarity H) := by
    unfold H
    rw [radial_factor,← mul_assoc,← pow_two]
    exact chir_square_commute.mul_right radial_commute
  have hp : polarity H * H = H * polarity H := by
    have hh : star H = H := actual_wilson_hermitian 1
    have hb : star (polarity H) = polarity H := polarity_star _ _ h
    rwa [star_mul,hh,hb] at hs
  have hsq : polarity H * polarity H = 1 := polarity_sq _ _ h
  refine ⟨unitary_factor _ _ h,hs,?_,?_⟩
  · change H * polarity H * (chir * polarity H) = _
    rw [← mul_assoc,← hc.eq,mul_assoc,mul_assoc,hsq,mul_one]
    exact gamma_left _
  · change chir * polarity H * (H * polarity H) = _
    rw [mul_assoc,← mul_assoc (polarity H),hp,mul_assoc H,hsq,mul_one]
    exact gamma_left _

theorem free_gradient_sum :
    (∑ μ : Fin 4, star (1 - shift (1:Config n) μ) * (1 - shift 1 μ)) =
      1 + 1 + wilsonX 1 + star (wilsonX 1) := by
  let W := actualWilsonFrame (1:Config n)
  have he (μ : Fin 4) : star (1-W.T μ) * (1-W.T μ) = W.lap μ + W.lap μ := by
    rw [W.lap_factor,← add_smul,show (1/2:ℂ) + 1/2 = 1 by norm_num,one_smul]
  change (∑ μ : Fin 4, star (1-W.T μ) * (1-W.T μ)) = 1+1+W.H0+star W.H0
  simp only [he,Finset.sum_add_distrib,split_wilson,star_add,even_star,odd_star]
  unfold evenPart
  abel

theorem free_gradient_identity :
    let H := wilsonH (1:Config n)
    let R := H * polarity H
    let V := chir * polarity H
    (28:ℂ) • (star (overlap 1) * overlap (1:Config n)) -
        (∑ μ : Fin 4, star (1 - shift (1:Config n) μ) * (1 - shift 1 μ)) =
      star (1+V) * ((7:ℂ) • (1:Op n) - R) * (1+V) + (R-1) + (R-1) := by
  let H := wilsonH (1:Config n)
  let R := H * polarity H
  let V := (chir : Op n) * polarity H
  have hv : star V * V = 1 := free_factors.1
  have hr : star R = R := free_factors.2.1
  have hx : R * V = wilsonX 1 := free_factors.2.2.1
  have hy : V * R = wilsonX 1 := free_factors.2.2.2
  have had : star V * R = star (wilsonX 1) := by rw [← hx,star_mul R V,hr]
  have hvv : star V * R * V = R := by rw [mul_assoc,hx,← hy,← mul_assoc,hv,one_mul]
  have hh : star (1+V) * R * (1+V) =
      R + star (wilsonX 1) + (wilsonX 1 + R) := by
    rw [star_add,star_one,add_mul,one_mul,mul_add,mul_one,add_mul,hvv,hx,had]
  have hd : (28:ℂ) • (star (overlap 1) * overlap (1:Config n)) =
      (7:ℂ) • (star (1+V) * (1+V)) := by
    change (28:ℂ) • (star ((1/2:ℂ) • (1+V)) * ((1/2:ℂ) • (1+V))) = _
    rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul]
    congr 1
    norm_num
  change _ = star (1+V) * ((7:ℂ) • (1:Op n) - R) * (1+V) + (R-1) + (R-1)
  rw [hd,free_gradient_sum,mul_sub,sub_mul,hh,mul_smul_comm,mul_one,smul_mul_assoc]
  abel

theorem no_extra_soft_modes :
    ((28:ℂ) • (star (overlap 1) * overlap (1:Config n)) -
      ∑ μ : Fin 4, star (1 - shift (1:Config n) μ) * (1 - shift 1 μ)).PosSemidef := by
  rw [free_gradient_identity]
  exact (((free_modulus.2).conjTranspose_mul_mul_same _).add free_modulus.1).add free_modulus.1

end XuGap.Su2Construction
end
