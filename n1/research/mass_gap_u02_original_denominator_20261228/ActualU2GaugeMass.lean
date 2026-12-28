import XuGap.ActualU2GWAlgebra
import XuGap.ActualU1GaugeContinuityU01
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option linter.unusedSectionVars false
namespace XuGap.ActualU2GaugeMass
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU1MatrixSpectralU01 ActualU1GaugeContinuityU01
variable {n:ℕ} [NeZero n]

theorem bump_nonnegative (u:Mat2) : 0 ≤ cutoffBump u := by
  unfold cutoffBump
  split <;> positivity

theorem collar_nonnegative (u:Mat2) : 0 ≤ collar u := by
  apply integral_nonneg
  intro v
  exact mul_nonneg (bump_nonnegative _) (bump_nonnegative _)

theorem gauge_density_nonnegative (β:ℝ) (U:Config n) : 0≤gaugeDensity β U := by
  unfold gaugeDensity
  repeat' apply Finset.prod_nonneg; intro _ _
  split
  · exact mul_nonneg (Real.exp_nonneg _) (collar_nonnegative _)
  · norm_num

theorem collar_identity_positive : 0<collar (1:Mat2) := by
  unfold collar
  simp only [star_one,one_mul]
  let f : SU2→ℝ := fun v => cutoffBump (fundamental v)*cutoffBump (fundamental v)
  have hfc : Continuous f := (cutoffBump_continuous.comp fundamental_continuous).mul (cutoffBump_continuous.comp fundamental_continuous)
  have hfint : Integrable f gaugeHaar := hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hfpos : 0≤f := fun v=>mul_nonneg (bump_nonnegative _) (bump_nonnegative _)
  have hfone : f (1:SU2)≠0 := by
    unfold f cutoffBump fundamental XuGap.ActualSU2HaarU01.mat traceReal Matrix.trace
    change (if (240:ℝ)^2*(2-(∑ i:Fin 2,(1:Mat2) i i).re)<1 then _ else _) * _ ≠ 0
    simp [Fin.sum_univ_two,Matrix.one_apply]
  exact integral_pos_of_integrable_nonneg_nonzero hfc hfint hfpos hfone

def identityConfig (n:ℕ) : Config n := fun _=>1

theorem identity_gauge_positive (β:ℝ) : 0<gaugeDensity β (identityConfig n) := by
  unfold gaugeDensity
  apply Finset.prod_pos
  intro x _
  apply Finset.prod_pos
  intro μ _
  apply Finset.prod_pos
  intro ν _
  split
  · have hpl : plaquette (identityConfig n) x μ ν=(1:Mat2) := by
      unfold plaquette identityConfig
      change (1:Mat2)*1*star 1*star 1=1
      simp
    rw [hpl,plaquetteWeight]
    exact mul_pos (Real.exp_pos _) collar_identity_positive
  · norm_num

theorem overlap_unitary_factor (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    star (chir*polarity (wilsonH U))*(chir*polarity (wilsonH U))=1 := by
  rw [star_mul,actual_polarity_star β U h,actual_chir_star,mul_assoc,←mul_assoc chir chir,actual_chir_sq,one_mul,actual_polarity_square β U h]

theorem massive_positive_isUnit (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) (m:ℝ) (hm:0<m) :
    IsUnit (massive U m) := by
  let V : Op n := chir*polarity (wilsonH U)
  have hV : ‖V‖=1 := unitary_norm V (overlap_unitary_factor β U h)
  let c : ℝ := (1+m)/2
  let d : ℝ := (m-1)/(m+1)
  have hc : 0<c := by dsimp [c]; positivity
  have hd : |d|<1 := by
    rw [abs_lt]
    constructor <;> dsimp [d]
    · apply (lt_div_iff₀ (by linarith : 0<m+1)).2
      linarith
    · apply (div_lt_iff₀ (by linarith : 0<m+1)).2
      linarith
  have hnorm : ‖(d:ℂ) • V‖<1 := by rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hV,mul_one]; exact hd
  have hu : IsUnit (1-(d:ℂ) • V) := isUnit_one_sub_of_norm_lt_one hnorm
  have hcc : (c:ℂ)≠0 := by exact_mod_cast hc.ne'
  have hcU : IsUnit ((c:ℂ) • (1:Op n)) := by
    rw [←Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr hcc).map (algebraMap ℂ (Op n))
  have hdEq : (c:ℂ)*(d:ℂ)=((m-1:ℝ):ℂ)/2 := by
    have hh : (m+1)≠0 := by linarith
    dsimp [c,d]
    push_cast
    have hmc : (m:ℂ)+1≠0 := by exact_mod_cast hh
    field_simp
    ring
  have he : massive U m=((c:ℂ) • (1:Op n))*(1-(d:ℂ) • V) := by
    unfold massive overlap
    change (m:ℂ) • (1:Op n) + ((1-m:ℝ):ℂ) • ((1/2:ℂ) • (1+V)) = _
    rw [smul_mul_assoc,one_mul,smul_sub,smul_smul,smul_smul,hdEq]
    dsimp [c]
    push_cast
    ext i j
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
    push_cast
    ring
  rw [he]
  exact hcU.mul hu

#print axioms bump_nonnegative
#print axioms collar_nonnegative
#print axioms gauge_density_nonnegative
#print axioms collar_identity_positive
#print axioms identity_gauge_positive
#print axioms overlap_unitary_factor
#print axioms massive_positive_isUnit
end
end XuGap.ActualU2GaugeMass
