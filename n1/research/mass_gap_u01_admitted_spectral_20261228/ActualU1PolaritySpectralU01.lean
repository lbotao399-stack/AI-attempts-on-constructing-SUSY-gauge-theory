import XuGap.ActualU1AdmittedPolarityU01
import XuGap.ActualU1SignScalarU01
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
set_option linter.unusedSectionVars false
namespace XuGap.ActualU1PolaritySpectralU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU1AdmittedPolarityU01
open ActualU1PolarityConvergenceU01 ActualU1SignScalarU01
open ActualU1WilsonGapAlgebraU01 ActualU1WilsonFrameU01
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
abbrev Mat (I:Type*) := Matrix I I ℂ

theorem scalar_sign_eval (x:ℝ) (h:0≤1-x^2/256) (hh:1-x^2/256<1) :
    (1/16*x)*bin (1-x^2/256)=if 0<x then 1 else -1 := by
  have hn : x≠0 := by intro hz; rw [hz] at hh; norm_num at hh
  have he := bin_sq _ h hh
  have hp := bin_nonneg _ h
  have hb : ((1/16*x)*bin (1-x^2/256))^2=1 := by
    rw [mul_pow,he,show 1-(1-x^2/256)=x^2/256 by ring]
    field_simp
    ring
  rcases lt_or_gt_of_ne hn with hx|hx
  · rw [if_neg (not_lt_of_ge hx.le)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show 1/16*x≤0 by linarith) hp]
  · rw [if_pos hx]
    nlinarith [mul_nonneg (show 0≤1/16*x by linarith) hp]

def spec (V:Mat I) (d:I→ℝ) : Mat I :=
  V*Matrix.diagonal (fun i=>(d i:ℂ))*star V
theorem spec_add (V:Mat I) (d e:I→ℝ) :
    spec V (d+e)=spec V d+spec V e := by
  unfold spec
  rw [show Matrix.diagonal (fun i=>((d+e) i:ℂ))=
    Matrix.diagonal (fun i=>(d i:ℂ))+Matrix.diagonal (fun i=>(e i:ℂ)) by
      ext i j; by_cases hij:i=j <;> simp [hij]]
  rw [mul_add,add_mul]
theorem spec_smul (V:Mat I) (r:ℝ) (d:I→ℝ) :
    spec V (r • d)=(r:ℂ) • spec V d := by
  unfold spec
  rw [show Matrix.diagonal (fun i=>((r • d) i:ℂ))=
    (r:ℂ) • Matrix.diagonal (fun i=>(d i:ℂ)) by
      ext i j; by_cases hij:i=j <;> simp [hij]]
  rw [mul_smul_comm,smul_mul_assoc]
theorem spec_sub (V:Mat I) (d e:I→ℝ) :
    spec V (d-e)=spec V d-spec V e := by
  unfold spec
  rw [show Matrix.diagonal (fun i=>((d-e) i:ℂ))=
    Matrix.diagonal (fun i=>(d i:ℂ))-Matrix.diagonal (fun i=>(e i:ℂ)) by
      ext i j; by_cases hij:i=j <;> simp [hij]]
  rw [mul_sub,sub_mul]
theorem spec_one (V:Mat I) (hV:V*star V=1) : spec V 1=1 := by
  simpa [spec,Matrix.diagonal_one] using hV
theorem spec_mul (V:Mat I) (hV:star V*V=1) (d e:I→ℝ) :
    spec V d*spec V e=spec V (d*e) := by
  unfold spec
  let D := Matrix.diagonal (fun i=>(d i:ℂ))
  let E := Matrix.diagonal (fun i=>(e i:ℂ))
  change (V*D*star V)*(V*E*star V)=_
  rw [show (V*D*star V)*(V*E*star V)=V*D*(star V*V)*E*star V by noncomm_ring,hV,mul_one,mul_assoc V D E]
  simp only [D,E,Matrix.diagonal_mul_diagonal,Pi.mul_apply,Complex.ofReal_mul]
theorem spec_pow (V:Mat I) (hV:star V*V=1) (hV':V*star V=1) (d:I→ℝ) (k:ℕ) :
    (spec V d)^k=spec V (d^k) := by
  induction k with
  | zero => simp [spec_one V hV']
  | succ k ih => rw [pow_succ,ih,spec_mul V hV,pow_succ]

def specLinear (V:Mat I) : (I→ℝ)→ₗ[ℝ] Mat I where
  toFun := spec V
  map_add' := spec_add V
  map_smul' r d := by
    rw [spec_smul]
    rfl

theorem spec_summation (V:Mat I) (F:ℕ→I→ℝ) (b:I→ℝ) (h:HasSum F b) :
    HasSum (fun k=>spec V (F k)) (spec V b) := by
  let L := specLinear V
  exact h.map L L.continuous_of_finiteDimensional

theorem spectral_series_identity {n:ℕ} [NeZero n] (H:ActualFiniteSU2OverlapU01.Op n)
    (hH:H.IsHermitian) (hs:‖slack H‖≤1023/1024)
    (hbound: ∀ i, (hH.eigenvalues i)^2≤256) :
    polarity H=spec hH.eigenvectorUnitary.val (fun i=>if 0<hH.eigenvalues i then 1 else -1) := by
  let V := hH.eigenvectorUnitary.val
  let d := hH.eigenvalues
  let R : Slot n→ℝ := fun i=>1-d i^2/256
  have hVL:star V*V=1 := hH.eigenvectorUnitary.property.1
  have hVR:V*star V=1 := hH.eigenvectorUnitary.property.2
  have hspec : H=spec V d := hH.spectral_theorem
  have hr : ∀ i, 0≤R i ∧ R i<1 := by
    intro i
    have hgap := hermitian_gap_from_slack H hH hs i
    dsimp [R,d]
    constructor <;> linarith [hbound i]
  have hslack : slack H=spec V R := by
    unfold slack
    rw [hspec,spec_pow V hVL hVR,show (1/256:ℂ)=((1/256:ℝ):ℂ) by norm_num,←spec_smul,←spec_one V hVR,←spec_sub]
    apply congrArg (spec V)
    funext i
    simp [R,div_eq_mul_inv]
    ring
  let F : ℕ→Slot n→ℝ := fun k=>fun i=>signCoeff k*(R i)^k
  have hf : HasSum F (fun i=>bin (R i)) := by
    rw [Pi.hasSum]
    intro i
    exact (bin_summable _ (by rw [Real.norm_of_nonneg (hr i).1]; exact (hr i).2)).of_norm.hasSum
  have he := spec_summation V F _ hf
  have hterms : ∀ k:ℕ, (signCoeff k:ℂ) • (slack H)^k=spec V (F k) := by
    intro k
    rw [hslack,spec_pow V hVL hVR,←spec_smul]
    rfl
  have hsum : (∑' k:ℕ,(signCoeff k:ℂ) • (slack H)^k)=spec V (fun i=>bin (R i)) := by
    simp_rw [hterms]
    exact he.tsum_eq
  unfold polarity
  rw [hsum]
  conv_lhs => rw [hspec]
  rw [show (1/16:ℂ)=((1/16:ℝ):ℂ) by norm_num,←spec_smul,spec_mul V hVL]
  change spec V _ = spec V (fun i=>if 0<d i then 1 else -1)
  apply congrArg (spec V)
  funext i
  change (1/16*d i)*bin (1-d i^2/256)=if 0<d i then 1 else -1
  exact scalar_sign_eval _ (hr i).1 (hr i).2

theorem actual_wilson_norm_bound {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) : ‖wilsonH U‖^2≤ (199/4:ℝ) := by
  let W := actualWilsonFrame U
  have hE := W.H_square_error (e:=1/40) (fun i j hij=>shift_commutator_admitted β U h i j hij)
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

theorem actual_polarity_is_spectral_sign {n:ℕ} [NeZero n] (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) :
    polarity (wilsonH U)=spec (actual_wilson_hermitian U).eigenvectorUnitary.val
      (fun i=>if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1) := by
  apply spectral_series_identity _ _ (actual_slack_admitted β U h)
  intro i
  have he := eigen_abs_le_norm _ (actual_wilson_hermitian U) i
  have hn := actual_wilson_norm_bound β U h
  nlinarith [sq_abs ((actual_wilson_hermitian U).eigenvalues i),
    abs_nonneg ((actual_wilson_hermitian U).eigenvalues i),norm_nonneg (wilsonH U)]

#print axioms scalar_sign_eval
#print axioms spec_summation
#print axioms spectral_series_identity
#print axioms actual_wilson_norm_bound
#print axioms actual_polarity_is_spectral_sign
end
end XuGap.ActualU1PolaritySpectralU01

-- Explicit audit-only public helper reports; original proof bodies unchanged.
#print axioms XuGap.ActualU1PolaritySpectralU01.spec_add
#print axioms XuGap.ActualU1PolaritySpectralU01.spec_mul
#print axioms XuGap.ActualU1PolaritySpectralU01.spec_one
#print axioms XuGap.ActualU1PolaritySpectralU01.spec_pow
#print axioms XuGap.ActualU1PolaritySpectralU01.spec_smul
#print axioms XuGap.ActualU1PolaritySpectralU01.spec_sub
