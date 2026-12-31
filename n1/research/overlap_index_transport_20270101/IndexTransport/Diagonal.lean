import IndexTransport.Sign

/-! The U01 spectral-series argument on arbitrary finite slots. Adapted from ActualU1PolaritySpectralU01, spectral_series_identity. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

open XuGap.ActualU1SignScalarU01
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H : Matrix I I ℂ}

theorem Covered.diagonal (a : Covered H) :
    matrixSign H = spec a.herm.eigenvectorUnitary.val
      (fun i => if 0 < a.herm.eigenvalues i then 1 else -1) := by
  let V := a.herm.eigenvectorUnitary.val
  let d := a.herm.eigenvalues
  let R : I→ℝ := fun i=>1-d i^2/256
  have hVL:star V*V=1 := a.herm.eigenvectorUnitary.property.1
  have hVR:V*star V=1 := a.herm.eigenvectorUnitary.property.2
  have hspec : H=spec V d := a.herm.spectral_theorem
  have hr : ∀ i, 0≤R i ∧ R i<1 := by
    intro i
    have p := a.bounds i
    dsimp [R,d]
    constructor <;> linarith [p.1,p.2]
  have hrest : rest H=spec V R := by
    unfold rest
    rw [hspec,spec_pow V hVL hVR,show (1/256:ℂ)=((1/256:ℝ):ℂ) by norm_num,←spec_smul,←spec_one V hVR,←spec_sub]
    apply congrArg (spec V)
    funext i
    simp [R,div_eq_mul_inv]
    ring
  let F : ℕ→I→ℝ := fun k=>fun i=>signCoeff k*(R i)^k
  have hf : HasSum F (fun i=>bin (R i)) := by
    rw [Pi.hasSum]
    intro i
    exact (bin_summable _ (by rw [Real.norm_of_nonneg (hr i).1]; exact (hr i).2)).of_norm.hasSum
  have he := spec_summation V F _ hf
  have hterms : ∀ k:ℕ, (signCoeff k:ℂ) • (rest H)^k=spec V (F k) := by
    intro k
    rw [hrest,spec_pow V hVL hVR,←spec_smul]
    rfl
  have hsum : (∑' k:ℕ,(signCoeff k:ℂ) • (rest H)^k)=spec V (fun i=>bin (R i)) := by
    simp_rw [hterms]
    exact he.tsum_eq
  unfold matrixSign
  rw [hsum]
  conv_lhs => rw [hspec]
  rw [show (1/16:ℂ)=((1/16:ℝ):ℂ) by norm_num,←spec_smul,spec_mul V hVL]
  change spec V _ = spec V (fun i=>if 0<d i then 1 else -1)
  apply congrArg (spec V)
  funext i
  change (1/16*d i)*bin (1-d i^2/256)=if 0<d i then 1 else -1
  exact scalar_sign_eval _ (hr i).1 (hr i).2

theorem Covered.involution (a : Covered H) :
    matrixSign H * matrixSign H = 1 := by
  let V := a.herm.eigenvectorUnitary
  let d := fun i => if 0 < a.herm.eigenvalues i then (1:ℝ) else -1
  have hd : d*d = 1 := by ext i; simp [d]; split <;> simp
  rw [a.diagonal,spec_mul V.val V.property.1 d d,hd,spec_one V.val V.property.2]

end IndexTransport

#print axioms IndexTransport.Covered.diagonal
#print axioms IndexTransport.Covered.involution
