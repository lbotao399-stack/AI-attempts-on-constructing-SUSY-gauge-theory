import Su2Fine.Support

/-! Use the exact factor two in the adjoint chord. The Wilson-frame Gram error is at most one half. The eigenvector calculation specializes ActualU1PolarityConvergenceU01 to the new constant. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU1PolarityConvergenceU01

theorem half_from_slack {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ) (hH : H.IsHermitian)
    (h : ‖(1:Matrix I I ℂ)-(1/256:ℂ) • H^2‖≤511/512) (i:I) :
    (1/2:ℝ)≤(hH.eigenvalues i)^2 := by
  let v := hH.eigenvectorBasis i
  have hv : ‖v‖=1 := hH.eigenvectorBasis.orthonormal.norm_eq_one i
  have hHv := hH.mulVec_eigenvectorBasis i
  have hHv2 : H^2 *ᵥ (fun j => v j)=(hH.eigenvalues i)^2 • (fun j => v j) := by
    rw [pow_two,←Matrix.mulVec_mulVec]
    change H*ᵥ (H*ᵥ ⇑(hH.eigenvectorBasis i))=_
    rw [hHv,Matrix.mulVec_smul,hHv,smul_smul,pow_two]
    rfl
  have hb := Matrix.l2_opNorm_mulVec ((1:Matrix I I ℂ)-(1/256:ℂ) • H^2) v
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,hHv2] at hb
  have hvec : (fun j => v j) - (1/256:ℂ) • ((hH.eigenvalues i)^2 • (fun j => v j)) =
      ((1-(hH.eigenvalues i)^2/256:ℝ):ℂ) • (fun j => v j) := by
    ext j
    simp
    ring
  rw [hvec] at hb
  change ‖((1-(hH.eigenvalues i)^2/256:ℝ):ℂ) • v‖≤
    ‖(1:Matrix I I ℂ)-(1/256:ℂ) • H^2‖*‖v‖ at hb
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hv,mul_one,mul_one] at hb
  have hh := (le_abs_self (1-(hH.eigenvalues i)^2/256)).trans (hb.trans h)
  linarith


variable [NeZero n] {β : ℝ} {U : Config n}

theorem sharp_slack (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    ‖slack (wilsonH U)‖ ≤ 511/512 := by
  let W := actualWilsonFrame U
  have hE := W.H_square_error (e:=1/60) (fun i j hij => closed_switch h i j hij)
  let E := W.H^2-1-W.gramSum
  have he : W.H^2=1+W.gramSum+E := by dsimp [E]; abel
  have hEn : ‖E‖≤1/2 := by dsimp [E]; linarith
  rw [← actual_H_literal U]
  change ‖(1:Op n) - (1/256:ℂ) • W.H^2‖ ≤ _
  rw [he,smul_add,←sub_sub]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,show ‖(1/256:ℂ)‖=1/256 by norm_num]
  linarith [psd_slack_norm W.gramSum W.gramSum_psd W.gramSum_norm]

theorem wilson_interval (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (i : Slot n) :
    707/1000 ≤ |(actual_wilson_hermitian U).eigenvalues i| ∧
      |(actual_wilson_hermitian U).eigenvalues i| ≤ 7293/1000 := by
  have hg := half_from_slack _ (actual_wilson_hermitian U) (sharp_slack h) i
  constructor
  · nlinarith [sq_abs ((actual_wilson_hermitian U).eigenvalues i),
        abs_nonneg ((actual_wilson_hermitian U).eigenvalues i)]
  exact (eigen_abs_le_norm _ (actual_wilson_hermitian U) i).trans
    (by nlinarith [bg_norm β U (as_background h)])

end XuGap.Su2Construction.Fine
end
