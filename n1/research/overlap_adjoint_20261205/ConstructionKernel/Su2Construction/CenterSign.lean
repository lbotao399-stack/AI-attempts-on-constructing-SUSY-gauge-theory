import Su2Construction.CenterSupport

/-! The spectral, symplectic and ordered reality arguments of
ActualU1PolaritySpectralU01, RealPolarity, HermitianMass and OrderedReality
on the full support of the corrected gauge factor. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01
open ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n] {B : Site n → Fin 4 → Fin 4 → ZMod 2}

theorem bg_norm (β:ℝ) (U:Config n)
    (h : U ∈ closure {V | backgroundWeight β B V ≠ 0}) : ‖wilsonH U‖^2≤ (199/4:ℝ) := by
  let W := actualWilsonFrame U
  have hE := W.H_square_error (e:=1/40) (fun i j hij=>background_switch B β U h i j hij)
  let E := W.H^2-1-W.gramSum
  have he : W.H^2=1+W.gramSum+E := by dsimp [E]; abel
  have hnorm := (norm_add_le (1+W.gramSum) E).trans
    (add_le_add (norm_add_le 1 W.gramSum) (show ‖E‖≤3/4 by dsimp [E]; linarith))
  rw [norm_one] at hnorm
  have hN : ‖W.H^2‖≤199/4 := by rw [he]; linarith [W.gramSum_norm]
  have hC := Matrix.l2_opNorm_conjTranspose_mul_self W.H
  change ‖star W.H*W.H‖=‖W.H‖*‖W.H‖ at hC
  rw [W.H_star,←pow_two,←pow_two] at hC
  rw [←actual_H_literal U,←hC]
  exact hN

theorem bg_sign (β:ℝ) (U:Config n)
    (h : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    polarity (wilsonH U)=spec (actual_wilson_hermitian U).eigenvectorUnitary.val
      (fun i=>if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1) := by
  apply spectral_series_identity _ _ (background_slack B β U h)
  intro i
  have he := eigen_abs_le_norm _ (actual_wilson_hermitian U) i
  have hn := bg_norm β U h
  nlinarith [sq_abs ((actual_wilson_hermitian U).eigenvalues i),
    abs_nonneg ((actual_wilson_hermitian U).eigenvalues i),norm_nonneg (wilsonH U)]

variable (β : ℝ) (U : Config n)

theorem bg_fixed_polarity (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    (slotSwap n).fixed (polarity (wilsonH U)) := by
  let J := slotSwap n
  have h := fixed_wilson U
  refine J.fixed_prod (J.fixed_smul (by simp [map_ofNat]) h)
    (J.fixed_series _ (polarity_series_summable _ (background_slack B β U ha)) ?_)
  intro k
  exact J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow
    (J.fixed_sub J.fixed_one (J.fixed_smul (by simp [map_ofNat]) (J.fixed_pow h 2))) k)

theorem bg_polarity_star (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    star (polarity (wilsonH U)) = polarity (wilsonH U) := by
  rw [bg_sign β U ha]
  unfold spec
  rw [star_mul,star_mul,star_star,Matrix.star_eq_conjTranspose (Matrix.diagonal _),
    Matrix.diagonal_conjTranspose]
  have h (d : Slot n → ℝ) : star (fun i => (d i:ℂ)) = fun i => (d i:ℂ) := by
    funext i
    simp
  rw [h,mul_assoc]

theorem bg_polarity_sq (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    polarity (wilsonH U) * polarity (wilsonH U) = 1 := by
  let V := (actual_wilson_hermitian U).eigenvectorUnitary
  let d := fun i => if 0 < (actual_wilson_hermitian U).eigenvalues i then (1:ℝ) else -1
  have hd : d*d = 1 := by ext i; simp [d]; split <;> simp
  rw [bg_sign β U ha, spec_mul V.val V.property.1 d d, hd,
    spec_one V.val V.property.2]

variable (m : ℝ)

theorem bg_hermitian_mass (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    star (chir * massive U m) = chir * massive U m := by
  rw [hermitian_form]
  simp [star_smul,chir_star,bg_polarity_star β U ha,show star (1/2:ℂ) = (1/2:ℂ) by norm_num]

theorem bg_fixed_mass (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    (slotSwap n).fixed (chir * massive U m) := by
  let J := slotSwap n
  rw [hermitian_form]
  have c : J.fixed chir := fixed_lift _ real_grading
  exact J.fixed_sum (J.fixed_smul (by simp [map_ofNat]) c)
    (J.fixed_smul (by simp [map_ofNat]) (J.fixed_smul (by simp [map_ofNat]) (J.fixed_sum c (bg_fixed_polarity β U ha))))

theorem bg_skew_majorana (ha : U ∈ closure {V | backgroundWeight β B V ≠ 0}) :
    Skew (orderedMatrix (majoranaMatrix U m)) := by
  rw [majorana_factor]
  intro i j
  exact skew_form _ (bg_hermitian_mass β U m ha) (bg_fixed_mass β U m ha) _ _

end XuGap.Su2Construction
end
