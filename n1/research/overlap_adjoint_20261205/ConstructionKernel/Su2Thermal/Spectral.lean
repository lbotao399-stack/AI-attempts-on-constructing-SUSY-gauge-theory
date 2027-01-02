import Su2Thermal.Wilson

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1PolaritySpectralU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU1PolaritySpectralU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU1AdmittedPolarityU01
open ActualU1PolarityConvergenceU01 ActualU1SignScalarU01
open ActualU1WilsonGapAlgebraU01 ActualU1WilsonFrameU01
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem spectral_series_identity {n:Shape} (H:ActualFiniteSU2OverlapU01.Op n)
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

theorem actual_wilson_norm_bound {n:Shape} (β:ℝ) (U:Config n)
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

theorem actual_polarity_is_spectral_sign {n:Shape} (β:ℝ) (U:Config n)
    (h:gaugeDensity β U≠0) :
    polarity (wilsonH U)=spec (actual_wilson_hermitian U).eigenvectorUnitary.val
      (fun i=>if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1) := by
  apply spectral_series_identity _ _ (actual_slack_admitted β U h)
  intro i
  have he := eigen_abs_le_norm _ (actual_wilson_hermitian U) i
  have hn := actual_wilson_norm_bound β U h
  nlinarith [sq_abs ((actual_wilson_hermitian U).eigenvalues i),
    abs_nonneg ((actual_wilson_hermitian U).eigenvalues i),norm_nonneg (wilsonH U)]

end
end Thermal.ActualU1PolaritySpectralU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u01_admitted_spectral_20261228/ActualU1SourceWellDefinedU01.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU1SourceWellDefinedU01
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open MeasureTheory
open ActualFiniteSU2OverlapU01 ActualU1GaugeContinuityU01
open ActualU1PolarityConvergenceU01

theorem shift_continuous {n:Shape} (μ:Fin 4) :
    Continuous (fun U:Config n=>shift U μ) := by
  apply continuous_matrix
  intro i j
  unfold shift
  split
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((adjColor_continuous i.2.2 j.2.2).comp (continuous_apply (i.1,μ))))
  · exact continuous_const

theorem wilsonH_continuous {n:Shape} :
    Continuous (fun U:Config n=>wilsonH U) := by
  unfold wilsonH wilsonX wilsonLap wilsonDiff
  apply continuous_const.mul
  apply continuous_const.add
  apply continuous_finset_sum
  intro μ _
  exact (continuous_const.sub (continuous_const.smul
      ((shift_continuous μ).add (shift_continuous μ).matrix_conjTranspose))).add
    (continuous_const.mul (continuous_const.smul
      ((shift_continuous μ).sub (shift_continuous μ).matrix_conjTranspose)))

def clippedSlack {n:Shape} (H:ActualFiniteSU2OverlapU01.Op n) : ActualFiniteSU2OverlapU01.Op n :=
  Complex.ofReal ((1023/1024:ℝ) / max (1023/1024:ℝ) ‖slack H‖) • slack H

theorem clippedSlack_continuous {n:Shape} : Continuous (clippedSlack (n:=n)) := by
  have hs : Continuous (slack (n:=n)) := by
    unfold slack
    fun_prop
  unfold clippedSlack
  apply Continuous.smul _ hs
  apply Complex.continuous_ofReal.comp
  apply continuous_const.div (continuous_const.max hs.norm)
  intro H
  exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem clippedSlack_norm {n:Shape} (H:ActualFiniteSU2OverlapU01.Op n) :
    ‖clippedSlack H‖≤1023/1024 := by
  unfold clippedSlack
  have hpos : 0<max (1023/1024:ℝ) ‖slack H‖ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

theorem clippedSlack_eq {n:Shape} (H:ActualFiniteSU2OverlapU01.Op n)
    (h:‖slack H‖≤1023/1024) : clippedSlack H=slack H := by
  simp [clippedSlack,max_eq_left h,show (1023/1024:ℝ)≠0 by norm_num]

def polarityExtension {n:Shape} (H:ActualFiniteSU2OverlapU01.Op n) :=
  ((1/16:ℂ) • H) * ∑' k : ℕ, (signCoeff k:ℂ) • (clippedSlack H)^k

theorem polarityExtension_continuous {n:Shape} : Continuous (polarityExtension (n:=n)) := by
  unfold polarityExtension
  apply (continuous_const.smul continuous_id).mul
  apply continuous_tsum (u:=fun k:ℕ => (1023/1024:ℝ)^k)
  · intro k
    exact continuous_const.smul (clippedSlack_continuous.pow k)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro k H
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one k)).trans
      (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) (clippedSlack_norm H) _)

theorem polarityExtension_eq_actual {n:Shape} (_β:ℝ) (U:Config n)
    (h:‖slack (wilsonH U)‖≤1023/1024) : polarityExtension (wilsonH U)=polarity (wilsonH U) := by
  unfold polarityExtension polarity
  rw [clippedSlack_eq _ h]

def majoranaExtension {n:Shape} (U:Config n) (m:ℝ) :=
  charge * ((m:ℂ) • 1 + ((1-m:ℝ):ℂ) •
    ((1/2:ℂ) • (1+chir*polarityExtension (wilsonH U))))

theorem majoranaExtension_continuous {n:Shape} (m:ℝ) :
    Continuous (fun U:Config n=>majoranaExtension U m) := by
  unfold majoranaExtension
  exact continuous_const.mul (continuous_const.add (continuous_const.smul
    (continuous_const.smul (continuous_const.add (continuous_const.mul
      (polarityExtension_continuous.comp wilsonH_continuous))))))

theorem majoranaExtension_eq_actual {n:Shape} (β m:ℝ) (U:Config n)
    (h:‖slack (wilsonH U)‖≤1023/1024) : majoranaExtension U m=majoranaMatrix U m := by
  simp [majoranaExtension,majoranaMatrix,massive,overlap,polarityExtension_eq_actual β U h]

theorem actual_weighted_word_continuous {n:Shape} (β m:ℝ) (k:ℕ)
    (f:Config n→Fin k→Slot n→ℂ) (hf:Continuous f)
    (hSupport:∀ U:Config n, gaugeDensity β U≠0 → ‖slack (wilsonH U)‖≤1023/1024) :
    Continuous (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)) := by
  let A := fun U:Config n=>orderedMatrix (majoranaExtension U m)
  let F := fun U:Config n=>fun j i=>f U j ((slotOrder n).symm i)
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    exact (continuous_apply _).comp ((continuous_apply _).comp hf)
  have he : (fun U:Config n=>(gaugeDensity β U:ℂ)*fieldWord U m k (f U)) =
      fun U=>(gaugeDensity β U:ℂ)*orderedWord (slotCount n) k (A U) (F U) := by
    funext U
    by_cases h:gaugeDensity β U=0
    · simp [h]
    · simp [A,F,fieldWord,majoranaExtension_eq_actual β m U (hSupport U h)]
  rw [he]
  exact (Complex.continuous_ofReal.comp (gaugeDensity_continuous β)).mul
    (orderedWord_continuous _ _ A F hA hF)

end
end Thermal.ActualU1SourceWellDefinedU01
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GWAlgebra.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU2GWAlgebra
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open ActualFiniteSU2OverlapU01 ActualU1PolaritySpectralU01 ActualU1AdmittedPolarityU01
open ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
variable {n:Shape}

theorem actual_chir_star : star (chir (n:=n))=chir := by
  unfold chir
  rw [liftSpin_star,grading_star]

theorem actual_chir_sq : chir (n:=n)*chir=1 := by
  unfold chir
  rw [liftSpin_mul,grading_sq,liftSpin_one]

theorem actual_polarity_square (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    polarity (wilsonH U)*polarity (wilsonH U)=1 := by
  let W := (actual_wilson_hermitian U).eigenvectorUnitary
  have hVL : star W.val*W.val=1 := W.property.1
  have hVR : W.val*star W.val=1 := W.property.2
  rw [actual_polarity_is_spectral_sign β U h,spec_mul _ hVL,←spec_one _ hVR]
  apply congrArg (spec W.val)
  funext i
  by_cases hi:0<(actual_wilson_hermitian U).eigenvalues i <;> simp [hi]

theorem actual_polarity_star (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    star (polarity (wilsonH U))=polarity (wilsonH U) := by
  rw [actual_polarity_is_spectral_sign β U h]
  unfold spec
  simp only [star_mul,star_star]
  rw [show star (Matrix.diagonal (fun i:Slot n => ((if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1 :ℝ):ℂ)))=
    Matrix.diagonal (fun i:Slot n => ((if 0<(actual_wilson_hermitian U).eigenvalues i then 1 else -1 :ℝ):ℂ)) by
      ext i j; by_cases hij:i=j <;> simp [Matrix.star_eq_conjTranspose,hij,eq_comm]]
  rw [mul_assoc]

end
end Thermal.ActualU2GWAlgebra
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_original_denominator_20261228/ActualU2SpinReality.lean at 7b56eecdf. -/
section
set_option maxRecDepth 2000
set_option maxHeartbeats 3000000
namespace Thermal.ActualU2SpinReality
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra
variable {n:Shape}

theorem liftSpin_transpose (M:SpinM) : (liftSpin (n:=n) M)ᵀ=liftSpin Mᵀ := by
  ext i j
  by_cases h:i.1=j.1 ∧ i.2.2=j.2.2
  · have h' : j.1=i.1 ∧ j.2.2=i.2.2 := ⟨h.1.symm,h.2.symm⟩
    change (if j.1=i.1 ∧ j.2.2=i.2.2 then M j.2.1 i.2.1 else 0) = (if i.1=j.1 ∧ i.2.2=j.2.2 then M j.2.1 i.2.1 else 0)
    rw [if_pos h,if_pos h']
  · have h' : ¬(j.1=i.1 ∧ j.2.2=i.2.2) := by intro hh; exact h ⟨hh.1.symm,hh.2.symm⟩
    change (if j.1=i.1 ∧ j.2.2=i.2.2 then M j.2.1 i.2.1 else 0) = (if i.1=j.1 ∧ i.2.2=j.2.2 then M j.2.1 i.2.1 else 0)
    rw [if_neg h,if_neg h']

theorem liftSpin_shift_star_commute (M:SpinM) (U:Config n) (μ:Fin 4) :
    liftSpin M * star (shift U μ)=star (shift U μ)*liftSpin M := by
  have h := congrArg star (liftSpin_shift_commute (star M) U μ).eq
  rw [star_mul,star_mul,liftSpin_star,star_star] at h
  exact h.symm

theorem liftSpin_lap_commute (M:SpinM) (U:Config n) (μ:Fin 4) :
    liftSpin M*wilsonLap U μ=wilsonLap U μ*liftSpin M := by
  unfold wilsonLap
  simp only [mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
  rw [(liftSpin_shift_commute M U μ).eq,liftSpin_shift_star_commute]

theorem liftSpin_diff_commute (M:SpinM) (U:Config n) (μ:Fin 4) :
    liftSpin M*wilsonDiff U μ=wilsonDiff U μ*liftSpin M := by
  unfold wilsonDiff
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
  rw [(liftSpin_shift_commute M U μ).eq,liftSpin_shift_star_commute]

end
end Thermal.ActualU2SpinReality
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_original_denominator_20261228/ActualU2GaugeMass.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU2GaugeMass
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU1MatrixSpectralU01 ActualU1GaugeContinuityU01
variable {n:Shape}

def identityConfig (n:Shape) : Config n := fun _=>1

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

end
end Thermal.ActualU2GaugeMass
end

/-! Rectangular adaptation of n1/research/mass_gap_u02_original_denominator_20261228/ActualU2VacuumSign.lean at 7b56eecdf. -/
section
namespace Thermal.ActualU2VacuumSign
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU2SpinReality ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2JDet ActualU2GaugeMass ActualU2PfaffianCongruence ActualU2PfaffianBinomial ActualU2PfaffianReal
open ActualU1SourceWellDefinedU01 ActualU1MatrixSpectralU01
variable {n:Shape}

theorem ordered_mul (A B:Op n) : orderedMatrix (A*B)=orderedMatrix A*orderedMatrix B := by
  change Matrix.reindexAlgEquiv ℂ ℂ (slotOrder n) (A*B)=_
  exact map_mul (Matrix.reindexAlgEquiv ℂ ℂ (slotOrder n)) A B

theorem ordered_transpose (A:Op n) : orderedMatrix Aᵀ=(orderedMatrix A)ᵀ := rfl

theorem slotCount_even (n:Shape) : Even (slotCount n) := by
  use 6*(n.space^3*n.time)
  rw [slotCount_eq]
  ring

end
end Thermal.ActualU2VacuumSign
end
