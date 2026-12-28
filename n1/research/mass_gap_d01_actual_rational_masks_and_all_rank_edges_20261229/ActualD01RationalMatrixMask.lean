import XuGap.ActualD01CollarEnergyExtension
import XuGap.ActualD01RationalScalarMask
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
namespace XuGap.ActualD01RationalMatrixMask
noncomputable section
open scoped Matrix ComplexOrder Matrix.L2OpNorm BigOperators Topology
open Filter MeasureTheory ActualFiniteSU2OverlapU01 ActualU1PolaritySpectralU01
open ActualD01CollarEnergyExtension ActualD01RationalScalarMask
variable {n:ℕ} [NeZero n]
def rationalDenominator (A:Op n) (t:ℝ) (m:ℕ):Op n:=
  A^(m+1)+((t^(m+1):ℝ):ℂ)•(1:Op n)
def rationalMatrix (A:Op n) (t:ℝ) (m:ℕ):Op n :=
  A^(m+1)*(rationalDenominator A t m)⁻¹
def denominatorValues (A:Op n) (hA:A.PosSemidef) (t:ℝ) (m:ℕ) (i:Slot n):ℝ:=
  hA.1.eigenvalues i^(m+1)+t^(m+1)
omit [NeZero n] in
theorem denominator_values_pos (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t) (m:ℕ) (i:Slot n):
    0<denominatorValues A hA t m i :=
  add_pos_of_nonneg_of_pos (pow_nonneg (hA.eigenvalues_nonneg i) _) (pow_pos ht _)
theorem psd_pow_spectral (A:Op n) (hA:A.PosSemidef) (m:ℕ):
    A^m=spec hA.1.eigenvectorUnitary.val (fun i=>hA.1.eigenvalues i^m) := by
  let V:=hA.1.eigenvectorUnitary.val
  let d:=hA.1.eigenvalues
  have hspec:A=spec V d:=hA.1.spectral_theorem
  exact (congrArg (fun B:Op n=>B^m) hspec).trans
    (spec_pow V hA.1.eigenvectorUnitary.property.1 hA.1.eigenvectorUnitary.property.2 d m)
theorem denominator_spectral (A:Op n) (hA:A.PosSemidef) (t:ℝ) (m:ℕ):
    rationalDenominator A t m=spec hA.1.eigenvectorUnitary.val (denominatorValues A hA t m) := by
  let V:=hA.1.eigenvectorUnitary.val
  let d:=hA.1.eigenvalues
  unfold rationalDenominator
  rw [psd_pow_spectral A hA,←spec_one V hA.1.eigenvectorUnitary.property.2,←spec_smul,←spec_add]
  apply congrArg (spec V)
  funext i
  simp [denominatorValues]
theorem denominator_right_inverse (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t) (m:ℕ):
    rationalDenominator A t m*
      spec hA.1.eigenvectorUnitary.val (fun i=>(denominatorValues A hA t m i)⁻¹)=1 := by
  let V:=hA.1.eigenvectorUnitary.val
  rw [denominator_spectral A hA, spec_mul V hA.1.eigenvectorUnitary.property.1,
    ←spec_one V hA.1.eigenvectorUnitary.property.2]
  apply congrArg (spec V)
  funext i
  simp [Pi.mul_apply,(denominator_values_pos A hA t ht m i).ne']
theorem denominator_det_nonzero (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t) (m:ℕ):
    (rationalDenominator A t m).det≠0 := by
  have he:=congrArg Matrix.det (denominator_right_inverse A hA t ht m)
  rw [Matrix.det_mul,Matrix.det_one] at he
  exact left_ne_zero_of_mul_eq_one he
theorem rational_matrix_spectral (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t) (m:ℕ):
    rationalMatrix A t m=spec hA.1.eigenvectorUnitary.val
      (fun i=>rationalRatio (hA.1.eigenvalues i) t m) := by
  let V:=hA.1.eigenvectorUnitary.val
  unfold rationalMatrix
  rw [psd_pow_spectral A hA,Matrix.inv_eq_right_inv (denominator_right_inverse A hA t ht m),
    spec_mul V hA.1.eigenvectorUnitary.property.1]
  rfl
/-- Strict high and exact equality approximants, both continuous in the PSD matrix and positive threshold. -/
def highApprox (A:Op n) (t:ℝ) (m:ℕ):Op n:=
  (2:ℂ)•(rationalMatrix A t m)^2-rationalMatrix A t m
def equalApprox (A:Op n) (t:ℝ) (m:ℕ):Op n :=
  (4:ℂ)•(rationalMatrix A t m*(1-rationalMatrix A t m))
theorem high_approx_spectral (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t) (m:ℕ):
    highApprox A t m=spec hA.1.eigenvectorUnitary.val
      (fun i=>2*(rationalRatio (hA.1.eigenvalues i) t m)^2-rationalRatio (hA.1.eigenvalues i) t m) := by
  let V:=hA.1.eigenvectorUnitary.val
  unfold highApprox
  rw [rational_matrix_spectral A hA t ht, spec_pow V hA.1.eigenvectorUnitary.property.1 hA.1.eigenvectorUnitary.property.2,
    show (2:ℂ)=((2:ℝ):ℂ) by norm_num,←spec_smul,←spec_sub]
  apply congrArg (spec V)
  rfl
theorem equal_approx_spectral (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t) (m:ℕ):
    equalApprox A t m=spec hA.1.eigenvectorUnitary.val
      (fun i=>4*rationalRatio (hA.1.eigenvalues i) t m*(1-rationalRatio (hA.1.eigenvalues i) t m)) := by
  let V:=hA.1.eigenvectorUnitary.val
  unfold equalApprox
  rw [rational_matrix_spectral A hA t ht,←spec_one V hA.1.eigenvectorUnitary.property.2,
    ←spec_sub,spec_mul V hA.1.eigenvectorUnitary.property.1,
    show (4:ℂ)=((4:ℝ):ℂ) by norm_num,←spec_smul]
  apply congrArg (spec V)
  funext i
  simp [Pi.mul_apply]
  ring
theorem high_approx_limit (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t):
    Tendsto (highApprox A t) atTop (nhds (psdMask A hA (fun x=>decide (t<x)))) := by
  let V:=hA.1.eigenvectorUnitary.val
  have he:Tendsto (fun m i=>2*(rationalRatio (hA.1.eigenvalues i) t m)^2-
      rationalRatio (hA.1.eigenvalues i) t m) atTop
      (nhds (fun i=>if t<hA.1.eigenvalues i then 1 else 0)):=tendsto_pi_nhds.2
    (fun i=>rational_strict_high_limit _ _ (hA.eigenvalues_nonneg i) ht)
  have hf:highApprox A t=fun m=>spec V (fun i=>2*(rationalRatio (hA.1.eigenvalues i) t m)^2-rationalRatio (hA.1.eigenvalues i) t m):=funext (high_approx_spectral A hA t ht)
  have hmask:psdMask A hA (fun x=>decide (t<x))=spec V (fun i=>if t<hA.1.eigenvalues i then 1 else 0):=by
    unfold psdMask
    apply congrArg (spec V)
    funext i
    by_cases hi:t<hA.1.eigenvalues i <;> simp [hi]
  rw [hf,hmask]
  exact (specLinear V).continuous_of_finiteDimensional.continuousAt.tendsto.comp he
theorem equal_approx_limit (A:Op n) (hA:A.PosSemidef) (t:ℝ) (ht:0<t):
    Tendsto (equalApprox A t) atTop (nhds (psdMask A hA (fun x=>decide (x=t)))) := by
  let V:=hA.1.eigenvectorUnitary.val
  have he:Tendsto (fun m i=>4*rationalRatio (hA.1.eigenvalues i) t m*
      (1-rationalRatio (hA.1.eigenvalues i) t m)) atTop
      (nhds (fun i=>if hA.1.eigenvalues i=t then 1 else 0)):=tendsto_pi_nhds.2
    (fun i=>rational_equal_height_limit _ _ (hA.eigenvalues_nonneg i) ht)
  have hf:equalApprox A t=fun m=>spec V (fun i=>4*rationalRatio (hA.1.eigenvalues i) t m*(1-rationalRatio (hA.1.eigenvalues i) t m)):=funext (equal_approx_spectral A hA t ht)
  have hmask:psdMask A hA (fun x=>decide (x=t))=spec V (fun i=>if hA.1.eigenvalues i=t then 1 else 0):=by
    unfold psdMask
    apply congrArg (spec V)
    funext i
    by_cases hi:hA.1.eigenvalues i=t <;> simp [hi]
  rw [hf,hmask]
  exact (specLinear V).continuous_of_finiteDimensional.continuousAt.tendsto.comp he
#print axioms denominator_values_pos
#print axioms psd_pow_spectral
#print axioms denominator_spectral
#print axioms denominator_right_inverse
#print axioms denominator_det_nonzero
#print axioms rational_matrix_spectral
#print axioms high_approx_spectral
#print axioms equal_approx_spectral
#print axioms high_approx_limit
#print axioms equal_approx_limit
end
end XuGap.ActualD01RationalMatrixMask
