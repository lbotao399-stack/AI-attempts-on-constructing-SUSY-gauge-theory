import SignedCellStrip
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Real Fourier synthesis with exactly prescribed spin coefficients
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open UnitAddTorus
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply coeff_shift)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)

def synth (X : Index → ℂ) : C(Torus,ℂ) := ∑' r, X r • mFourier r

theorem synth_sum {X : Index → ℂ} (h : Summable fun r => ‖X r‖) :
    HasSum (fun r => X r • mFourier r) (synth X) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded _ h fun r => ?_
  exact (norm_smul_le (X r) (mFourier r)).trans_eq (by rw [mFourier_norm,mul_one])

theorem basis_coeff (r s : Index) :
    coeffCLM r (mFourier s) = if r=s then 1 else 0 := by
  have h := coeff_shift (1 : C(Torus,ℂ)) r s
  rw [mul_one] at h
  have e : coeffCLM (r-s) 1 = if r-s=0 then 1 else 0 :=
    XuGap.ActualNativeHaarMatrix.coeff_one _
  rw [coeffCLM_apply] at e
  rw [coeffCLM_apply,h,e]
  simp only [sub_eq_zero]

theorem synth_coeff {X : Index → ℂ} (h : Summable fun r => ‖X r‖) (r : Index) :
    coeffCLM r (synth X) = X r := by
  have e := ((coeffCLM r).hasSum (synth_sum h)).tsum_eq.symm
  rw [e,tsum_eq_single r]
  · rw [map_smul,basis_coeff,if_pos rfl,smul_eq_mul,mul_one]
  · intro s hs
    rw [map_smul,basis_coeff,if_neg (Ne.symm hs),smul_zero]

theorem synth_val {X : Index → ℂ} (h : Summable fun r => ‖X r‖) (x : Torus) :
    synth X x = ∑' r, X r * charWeight (-r) (complexPoint (circleRep x) 0) := by
  have e := ((ContinuousMap.evalCLM ℂ x).hasSum (synth_sum h)).tsum_eq.symm
  change ContinuousMap.evalCLM ℂ x (synth X) = _
  rw [e]
  apply tsum_congr
  intro r
  rw [real_char_eq,neg_neg,circleRep_right]
  rfl

def assemble (X : Index → Matrix I J SOp) : Sym I J :=
  fun i j => synth (fun r => entryCLM i.2 j.2 (X r i.1 j.1))

theorem spin_entry_le (i j : Fin 4) (T : SOp) : ‖entryCLM i j T‖ ≤ ‖T‖ := by
  rw [entryCLM_apply]
  refine (PiLp.norm_apply_le _ _).trans ((T.le_opNorm _).trans ?_)
  simp [ActualNativeBandHaar.basisSpin,EuclideanSpace.norm_single]

theorem spin_summable {X : Index → SOp} (h : Summable fun r => ‖X r‖) (i j : Fin 4) :
    Summable fun r => ‖entryCLM i j (X r)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => spin_entry_le i j (X r)) h

theorem assemble_coeff {X : Index → Matrix I J SOp}
    (h : ∀ i j, Summable fun r => ‖X r i j‖) : coeff (assemble X) = X := by
  funext r
  ext i j : 1
  apply operator_ext
  intro μ ν
  rw [coeff_entry,← coeffCLM_apply]
  exact synth_coeff (spin_summable (h i j) μ ν) r

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.synth
#print axioms XuGap.MagneticGrid.SignedCell.synth_sum
#print axioms XuGap.MagneticGrid.SignedCell.basis_coeff
#print axioms XuGap.MagneticGrid.SignedCell.synth_coeff
#print axioms XuGap.MagneticGrid.SignedCell.synth_val
#print axioms XuGap.MagneticGrid.SignedCell.assemble
#print axioms XuGap.MagneticGrid.SignedCell.spin_entry_le
#print axioms XuGap.MagneticGrid.SignedCell.spin_summable
#print axioms XuGap.MagneticGrid.SignedCell.assemble_coeff

/-!
# Analytic synthesis on a fixed momentum strip
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open UnitAddTorus
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply coeff_shift)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)

def wave (r : Index) : CArgs →L[ℂ] ℂ :=
  -Complex.I • ∑ μ : Fin 4, ((-r) μ : ℂ) • (ContinuousLinearMap.proj μ : CArgs →L[ℂ] ℂ)

theorem wave_apply (r : Index) (z : CArgs) :
    wave r z = -Complex.I * ∑ μ : Fin 4, ((-r) μ : ℂ) * z μ := by
  simp [wave,ContinuousLinearMap.sum_apply]

theorem wave_norm (r : Index) : ‖wave r‖ ≤ indexLength r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (length_nonneg r) ?_
  intro z
  rw [wave_apply,norm_mul,norm_neg,Complex.norm_I,one_mul,indexLength,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_mul,Pi.neg_apply,Int.cast_neg,norm_neg,Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z μ) (abs_nonneg _)

theorem wave_diff (s : ℂ) (r : Index) (z : CArgs) :
    HasFDerivAt (fun p => s * charWeight (-r) p)
      (s • charWeight (-r) z • wave r) z := by
  have h := ((wave r).hasFDerivAt (x:=z)).cexp.const_mul s
  simpa only [charWeight,wave_apply] using h

variable {c : ℝ} {z : CArgs} {X : Index → ℂ}

theorem wave_weight (r : Index) (hz : ∀ μ, |(z μ).im| < c) :
    ‖charWeight (-r) z‖ ≤ Real.exp (c * indexLength r) := by
  rw [charWeight_norm]
  apply Real.exp_le_exp.mpr
  rw [indexLength,Finset.mul_sum]
  refine Finset.sum_le_sum fun μ _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul,Pi.neg_apply,Int.cast_neg,abs_neg,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hz μ).le (abs_nonneg _)

def analyticSum (X : Index → ℂ) (z : CArgs) := ∑' r, X r * charWeight (-r) z

theorem analytic_bound (h : Summable fun r => Real.exp (c*indexLength r)*‖X r‖)
    (hz : ∀ μ, |(z μ).im| < c) :
    ‖analyticSum X z‖ ≤ ∑' r, Real.exp (c*indexLength r)*‖X r‖ := by
  have e (r : Index) : ‖X r*charWeight (-r) z‖ ≤ Real.exp (c*indexLength r)*‖X r‖ := by
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (wave_weight r hz) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum e h)

theorem analytic_diff (h : Summable fun r => (1+indexLength r)*Real.exp (c*indexLength r)*‖X r‖)
    (hz : ∀ μ, |(z μ).im| < c) : DifferentiableAt ℂ (analyticSum X) z := by
  let U := {p : CArgs | ∀ μ, |(p μ).im| < c}
  have ho : IsOpen U := by
    unfold U
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun μ => isOpen_lt
      (Complex.continuous_im.comp (continuous_apply μ)).abs continuous_const
  obtain ⟨d,hd,he⟩ := Metric.isOpen_iff.mp ho z hz
  have hp := Metric.mem_ball_self (x:=z) hd
  have hs : Summable (fun r => X r * charWeight (-r) z) := by
    refine Summable.of_norm_bounded _ h fun r => ?_
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((wave_weight r hz).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [length_nonneg r]))) (norm_nonneg _)
  refine (hasFDerivAt_tsum_of_isPreconnected h Metric.isOpen_ball
    (convex_ball z d).isPreconnected (fun r y _ => wave_diff (X r) r y) ?_ hp hs hp).differentiableAt
  intro r y hy
  refine (norm_smul_le (X r) (charWeight (-r) y • wave r)).trans ?_
  have h1 := wave_weight r (show ∀ μ, |(y μ).im| < c from he hy)
  have h2 := (wave_norm r).trans (show indexLength r ≤ 1+indexLength r by linarith)
  exact (mul_le_mul_of_nonneg_left
    ((norm_smul_le (charWeight (-r) y) (wave r)).trans (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le))
    (norm_nonneg (X r))).trans_eq (by ring)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.wave
#print axioms XuGap.MagneticGrid.SignedCell.wave_apply
#print axioms XuGap.MagneticGrid.SignedCell.wave_norm
#print axioms XuGap.MagneticGrid.SignedCell.wave_diff
#print axioms XuGap.MagneticGrid.SignedCell.wave_weight
#print axioms XuGap.MagneticGrid.SignedCell.analyticSum
#print axioms XuGap.MagneticGrid.SignedCell.analytic_bound
#print axioms XuGap.MagneticGrid.SignedCell.analytic_diff

/-!
# Rectangular Schur control in the physical operator norm
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open scoped Matrix.L2OpNorm
open Matrix
variable [Fintype I] [Fintype J] [DecidableEq J] {X : Matrix I J ℂ} {C D : ℝ}

omit [Fintype I] [DecidableEq J] in
theorem row_energy (X : Matrix I J ℂ) (v : J → ℂ) (i : I) (h : ∑ j, ‖X i j‖ ≤ C) :
    ‖(X *ᵥ v) i‖^2 ≤ C * ∑ j, ‖X i j‖ * ‖v j‖^2 := by
  have he (j : J) : ‖X i j * v j‖^2 = ‖X i j‖ * (‖X i j‖ * ‖v j‖^2) := by
    rw [norm_mul,mul_pow,sq ‖X i j‖,mul_assoc]
  rw [mulVec,dotProduct]
  have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    (fun j _ => norm_nonneg (X i j))
    (fun j _ => mul_nonneg (norm_nonneg (X i j)) (sq_nonneg ‖v j‖))
    (fun j _ => he j)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hs.trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => by positivity)))

theorem schur_operator (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hr : ∀ i, ∑ j, ‖X i j‖ ≤ C) (hc : ∀ j, ∑ i, ‖X i j‖ ≤ D) :
    ‖X‖ ≤ Real.sqrt (C*D) := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (mul_nonneg hC hD),PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖(X.toEuclideanLin v) i‖^2) ≤ _
  rw [toEuclideanLin_apply]
  refine (Finset.sum_le_sum fun i _ => row_energy X (fun j => v j) i (hr i)).trans ?_
  rw [←Finset.mul_sum,Finset.sum_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

theorem schur_equal (hC : 0 ≤ C) (hr : ∀ i, ∑ j, ‖X i j‖ ≤ C)
    (hc : ∀ j, ∑ i, ‖X i j‖ ≤ C) : ‖X‖ ≤ C := by
  simpa only [Real.sqrt_mul_self hC] using schur_operator hC hC hr hc

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.row_energy
#print axioms XuGap.MagneticGrid.SignedCell.schur_operator
#print axioms XuGap.MagneticGrid.SignedCell.schur_equal

/-!
# From a countable spin kernel to a bounded holomorphic matrix
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength displacementEquiv)
open XuGap.ActualNativeTorusWeight
open XuGap.ActualNativeQColor (SOp COp spinLiftCLM spinLiftCLM_apply)
open XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualStationaryCountableMarkedProduct948 (positive_product_sum)
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {m L : ℕ} {I J K H : Type} {a b δ : ℝ}

open scoped Matrix.L2OpNorm
open UnitAddTorus
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply coeff_shift)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)

def bill (c : ℝ) (r : Index) (T : SOp) :=
  (1+indexLength r) * Real.exp (c * indexLength r) * ‖T‖

theorem bill_nonneg (c : ℝ) (r : Index) (T : SOp) : 0 ≤ bill c r T := by
  have h := length_nonneg r
  unfold bill
  positivity

variable {c : ℝ} {Y : Index → SOp} {X : Index → Matrix I J SOp}

theorem bill_summable (hc : 0 ≤ c) (h : Summable fun r => bill c r (Y r)) :
    Summable fun r => ‖Y r‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by linarith [length_nonneg r]) (Real.one_le_exp (mul_nonneg hc (length_nonneg r))))) h

theorem bill_entry (h : Summable fun r => bill c r (Y r)) (i j : Fin 4) :
    Summable fun r => (1+indexLength r) * Real.exp (c*indexLength r) * ‖entryCLM i j (Y r)‖ := by
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) h
  · have h0 := length_nonneg r
    positivity
  · have h0 := length_nonneg r
    exact mul_le_mul_of_nonneg_left (spin_entry_le i j (Y r)) (by positivity)

def extendKernel (X : Index → Matrix I J SOp) : Extension I J :=
  fun z i j => analyticSum (fun r => entryCLM i.2 j.2 (X r i.1 j.1)) z

theorem assemble_continues (hc : 0 ≤ c)
    (h : ∀ i j, Summable fun r => bill c r (X r i j)) :
    Continues (assemble X) (extendKernel X) c := by
  constructor
  · exact fun _ hz i j => analytic_diff (bill_entry (h i.1 j.1) i.2 j.2) hz
  · intro z d
    ext i j
    simp only [extendKernel,analyticSum,charWeight_periodic]
  · exact fun x i j => synth_val (spin_summable (bill_summable hc (h i.1 j.1)) i.2 j.2) x

theorem assemble_entry {z : CArgs} (hz : ∀ μ, |(z μ).im| < c)
    (h : ∀ i j, Summable fun r => bill c r (X r i j)) (i : I × Fin 4) (j : J × Fin 4) :
    ‖extendKernel X z i j‖ ≤ ∑' r, bill c r (X r i.1 j.1) := by
  let Y := fun r => X r i.1 j.1
  have e (r : Index) :
      Real.exp (c*indexLength r)*‖entryCLM i.2 j.2 (Y r)‖ ≤ bill c r (Y r) :=
    mul_le_mul (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [length_nonneg r]))
      (spin_entry_le _ _ _) (norm_nonneg _) (by have h0 := length_nonneg r; positivity)
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) e (h i.1 j.1)
  exact (analytic_bound hs hz).trans (hs.tsum_le_tsum e (h i.1 j.1))

theorem assemble_strip [Fintype I] [Fintype J] [DecidableEq J] {C : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h : ∀ i j, Summable fun r => bill c r (X r i j))
    (hr : ∀ i, ∑ j, ∑' r, bill c r (X r i j) ≤ C)
    (hl : ∀ j, ∑ i, ∑' r, bill c r (X r i j) ≤ C) :
    Strip (assemble X) (extendKernel X) c (4*C) := by
  refine ⟨assemble_continues hc h,?_⟩
  intro z hz
  apply schur_equal (by positivity)
  · intro i
    refine (Finset.sum_le_sum fun j _ => assemble_entry hz h i j).trans ?_
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,←Finset.mul_sum] using mul_le_mul_of_nonneg_left (hr i.1) (by norm_num : (0:ℝ) ≤ 4)
  · intro j
    refine (Finset.sum_le_sum fun i _ => assemble_entry hz h i j).trans ?_
    rw [Fintype.sum_prod_type]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,←Finset.mul_sum] using mul_le_mul_of_nonneg_left (hl j.1) (by norm_num : (0:ℝ) ≤ 4)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.bill
#print axioms XuGap.MagneticGrid.SignedCell.bill_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.bill_summable
#print axioms XuGap.MagneticGrid.SignedCell.bill_entry
#print axioms XuGap.MagneticGrid.SignedCell.extendKernel
#print axioms XuGap.MagneticGrid.SignedCell.assemble_continues
#print axioms XuGap.MagneticGrid.SignedCell.assemble_entry
#print axioms XuGap.MagneticGrid.SignedCell.assemble_strip
