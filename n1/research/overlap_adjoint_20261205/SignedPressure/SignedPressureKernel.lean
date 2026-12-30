import SignedPressureSegment

/-!
# The integrated kernel is the real spectral logarithm
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {Z U : Matrix I I ℂ} {t B : ℝ}

def rayOperator (Z : Matrix I I ℂ) (t : ℝ) := (Z-1)*Ring.inverse (gramSegment t Z)
def gramLog (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∫ t in (0:ℝ)..1, rayOperator Z t i j

theorem spectral_sub_one (hu : U*Uᴴ=1) (d : I → ℝ)
    (he : Z=U*Matrix.diagonal (fun i => (d i:ℂ))*Uᴴ) :
    Z-1=U*Matrix.diagonal (fun i => (d i:ℂ)-1)*Uᴴ := by
  have hd : Matrix.diagonal (fun i => (d i:ℂ)-1) =
      Matrix.diagonal (fun i => (d i:ℂ)) - (1 : Matrix I I ℂ) := by
    rw [← Matrix.diagonal_one,Matrix.diagonal_sub]
  rw [hd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hu,he]

theorem ray_operator_spectral (hz : Z.PosSemidef) (hu : IsUnit Z)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let V : Matrix I I ℂ := hz.1.eigenvectorUnitary
    rayOperator Z t =
      V*Matrix.diagonal (fun i => (raySlope (hz.1.eigenvalues i) t:ℂ))*Vᴴ := by
  intro V
  have hU : Vᴴ*V=1 := hz.1.eigenvectorUnitary.property.1
  have hV : V*Vᴴ=1 := hz.1.eigenvectorUnitary.property.2
  rw [rayOperator,spectral_sub_one hV hz.1.eigenvalues hz.1.spectral_theorem,
    (gram_segment_inverse hz hu ht).2,spectral_product hU]
  simp only [raySlope,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_inv,div_eq_mul_inv]

theorem spectral_entry (U : Matrix I I ℂ) (d : I → ℂ) (i j : I) :
    (U * Matrix.diagonal d * Uᴴ) i j = ∑ h, U i h * d h * Uᴴ h j := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal]

theorem ray_entry_cont (hz : Z.PosSemidef) (hu : IsUnit Z) (i j : I) :
    ContinuousOn (fun t => rayOperator Z t i j) (Set.Icc 0 1) := by
  let V : Matrix I I ℂ := hz.1.eigenvectorUnitary
  refine (continuousOn_finset_sum Finset.univ (fun h _ =>
    raySlope_column (unit_eigen_pos hz hu h) (V i h) (Vᴴ h j))).congr ?_
  intro t ht
  dsimp only
  rw [ray_operator_spectral hz hu ht,spectral_entry]

theorem gramLog_spectral (hz : Z.PosSemidef) (hu : IsUnit Z) :
    let V : Matrix I I ℂ := hz.1.eigenvectorUnitary
    gramLog Z = V * Matrix.diagonal (fun i => (Real.log (hz.1.eigenvalues i):ℂ)) * Vᴴ := by
  intro V
  ext i j
  rw [gramLog,Matrix.of_apply,spectral_entry]
  let d := hz.1.eigenvalues
  let f := fun h t => V i h * (raySlope (d h) t:ℂ) * Vᴴ h j
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ h, f h t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      dsimp only
      rw [ray_operator_spectral hz hu ht,spectral_entry]
    _ = _ := by
      rw [intervalIntegral.integral_finset_sum (f:=f) (fun h _ =>
        (raySlope_column (unit_eigen_pos hz hu h) (V i h) (Vᴴ h j)).intervalIntegrable_of_Icc zero_le_one)]
      refine Finset.sum_congr rfl fun h _ => ?_
      unfold f d
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
        raySlope_complex (unit_eigen_pos hz hu h)]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.rayOperator
#print axioms XuGap.MagneticGrid.SignedCell.gramLog
#print axioms XuGap.MagneticGrid.SignedCell.spectral_sub_one
#print axioms XuGap.MagneticGrid.SignedCell.ray_operator_spectral
#print axioms XuGap.MagneticGrid.SignedCell.spectral_entry
#print axioms XuGap.MagneticGrid.SignedCell.ray_entry_cont
#print axioms XuGap.MagneticGrid.SignedCell.gramLog_spectral

/-!
# Real extensive pressure from the diagonal of the same logarithm
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {Z U : Matrix I I ℂ} {t B : ℝ}

theorem gramLog_trace (hz : Z.PosSemidef) (hu : IsUnit Z) :
    (gramLog Z).trace = (Real.log Z.det.re : ℂ) := by
  let V : Matrix I I ℂ := hz.1.eigenvectorUnitary
  have hV : Vᴴ*V=1 := hz.1.eigenvectorUnitary.property.1
  have he : Z.det.re = ∏ i, hz.1.eigenvalues i := by
    have e : Z.det = ((∏ i, hz.1.eigenvalues i:ℝ) : ℂ) :=
      hz.1.det_eq_prod_eigenvalues.trans (Complex.ofReal_prod _ _).symm
    rw [e,Complex.ofReal_re]
  rw [gramLog_spectral hz hu,Matrix.trace_mul_cycle,hV,Matrix.one_mul,Matrix.trace_diagonal,he,
    Real.log_prod _ _ (fun i _ => (unit_eigen_pos hz hu i).ne'),Complex.ofReal_sum]

theorem gramLog_re_diagonal (hz : Z.PosSemidef) (hu : IsUnit Z) :
    Real.log Z.det.re = ∑ i, ((gramLog Z) i i).re := by
  have he := congrArg Complex.re (gramLog_trace hz hu)
  simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.ofReal_re] using he.symm

theorem gramLog_self (hz : Z.PosSemidef) (hu : IsUnit Z) :
    (gramLog Z)ᴴ = gramLog Z := by
  rw [gramLog_spectral hz hu,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    diagonal_conjTranspose,Matrix.mul_assoc]
  simp only [Pi.star_def,Complex.star_def,Complex.conj_ofReal,Function.comp_def]

theorem gramLog_det_real (hz : Z.PosSemidef) (hu : IsUnit Z) :
    0 < Z.det.re ∧ Real.exp (∑ i, ((gramLog Z) i i).re) = Z.det.re := by
  have h : 0 < Z.det.re := by
    have e : Z.det = ((∏ i, hz.1.eigenvalues i:ℝ) : ℂ) :=
      hz.1.det_eq_prod_eigenvalues.trans (Complex.ofReal_prod _ _).symm
    rw [e,Complex.ofReal_re]
    exact Finset.prod_pos (fun i _ => unit_eigen_pos hz hu i)
  exact ⟨h,by rw [←gramLog_re_diagonal hz hu,Real.exp_log h]⟩

theorem gram_psd (W P : Matrix I I ℂ) (hp : P*P=P) (hh : Pᴴ=P) :
    (W*Wᴴ+1-P).PosSemidef := by
  have he : (1-P)*(1-P)ᴴ=1-P := by
    rw [conjTranspose_sub,conjTranspose_one,hh,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  have h := (posSemidef_self_mul_conjTranspose W).add (posSemidef_self_mul_conjTranspose (1-P))
  rwa [he,←add_sub_assoc] at h

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.gramLog_trace
#print axioms XuGap.MagneticGrid.SignedCell.gramLog_re_diagonal
#print axioms XuGap.MagneticGrid.SignedCell.gramLog_self
#print axioms XuGap.MagneticGrid.SignedCell.gramLog_det_real
#print axioms XuGap.MagneticGrid.SignedCell.gram_psd

/-!
# Integration of simultaneous weighted row and column estimates
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

open MeasureTheory
variable [Fintype I] {C D : ℝ}

theorem integrated_line (w : I → ℝ) (F : ℝ → I → ℂ) (g : ℝ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, ContinuousOn (fun t => F t i) (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1))
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∑ i, w i * ‖F t i‖ ≤ g t) :
    ∑ i, w i * ‖∫ t in (0:ℝ)..1, F t i‖ ≤ ∫ t in (0:ℝ)..1, g t := by
  let f := fun i t => w i * ‖F t i‖
  have hc (i) : ContinuousOn (f i) (Set.Icc 0 1) := continuousOn_const.mul (hf i).norm
  have hi (i) := (hc i).intervalIntegrable_of_Icc zero_le_one (μ:=volume)
  calc
    _ ≤ ∑ i, ∫ t in (0:ℝ)..1, f i t := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold f
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm zero_le_one) (hw i)
    _ = ∫ t in (0:ℝ)..1, ∑ i, f i t :=
      (intervalIntegral.integral_finset_sum (fun i _ => hi i)).symm
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_finset_sum Finset.univ fun i _ => hc i).intervalIntegrable_of_Icc zero_le_one)
      (hg.intervalIntegrable_of_Icc zero_le_one) h

theorem integrated_both (w : I → I → ℝ) (F : ℝ → Matrix I I ℂ) (g : ℝ → ℝ)
    (hw : ∀ i j, 0 ≤ w i j)
    (hf : ∀ i j, ContinuousOn (fun t => F t i j) (Set.Icc 0 1))
    (hg : ContinuousOn g (Set.Icc 0 1))
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, Both w (F t) (g t)) :
    Both w (Matrix.of fun i j => ∫ t in (0:ℝ)..1, F t i j) (∫ t in (0:ℝ)..1, g t) := by
  constructor
  · intro i
    exact integrated_line (w i) (fun t => F t i) g (hw i) (hf i) hg (fun t ht => (h t ht).1 i)
  · intro j
    exact integrated_line (fun i => w i j) (fun t i => F t i j) g
      (fun i => hw i j) (fun i => hf i j) hg (fun t ht => (h t ht).2 j)

omit [Fintype I] in
theorem slope_envelope {r t : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ t)
    (h : r ≤ C*D) (k : t*r ≤ 1+D) :
    r ≤ (1+2*D) * raySlope (1+C) t := by
  rw [raySlope,add_sub_cancel_left,←mul_div_assoc,le_div_iff₀]
  · unfold rayValue
    linarith only [h,mul_le_mul_of_nonneg_left k hc]
  · unfold rayValue
    nlinarith [mul_nonneg ht hc]

theorem envelope_both {X : Matrix I I ℂ} {w : I → I → ℝ} {t : ℝ}
    (hc : 0 ≤ C) (ht : 0 ≤ t)
    (h : Both w X (C*D)) (k : Both w ((t:ℂ) • X) (1+D)) :
    Both w X ((1+2*D) * raySlope (1+C) t) := by
  constructor
  · intro i
    apply slope_envelope hc ht (h.1 i)
    rw [Finset.mul_sum]
    simpa only [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht,mul_left_comm] using k.1 i
  · intro j
    apply slope_envelope hc ht (h.2 j)
    rw [Finset.mul_sum]
    simpa only [Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg ht,mul_left_comm] using k.2 j

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.integrated_line
#print axioms XuGap.MagneticGrid.SignedCell.integrated_both
#print axioms XuGap.MagneticGrid.SignedCell.slope_envelope
#print axioms XuGap.MagneticGrid.SignedCell.envelope_both

/-!
# The logarithmic price of the integrated inverse
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J : Type} {a b δ : ℝ}

variable [Fintype I] [DecidableEq I] {Z : Matrix I I ℂ} {w : I → I → ℝ} {t C D : ℝ}

theorem identity_both (hw : ∀ i, w i i=1) : Both w (1 : Matrix I I ℂ) 1 := by
  constructor
  · intro i
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by simp [Matrix.one_apply,Ne.symm hj])]
    simp [hw]
  · intro j
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ hi => by simp [Matrix.one_apply,hi])]
    simp [hw]

theorem ray_cancellation (hu : IsUnit (gramSegment t Z)) :
    (t:ℂ) • rayOperator Z t = 1 - Ring.inverse (gramSegment t Z) := by
  have h := Ring.mul_inverse_cancel _ hu
  conv_lhs at h => lhs; rw [gramSegment_eq]
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul] at h
  exact eq_sub_of_add_eq' h

theorem ray_weight (ht : t ∈ Set.Icc (0:ℝ) 1) (hw : ∀ i j, 0 ≤ w i j)
    (hi : ∀ i, w i i=1) (hm : ∀ i j k, w i k ≤ w i j*w j k)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hx : Both w (Z-1) C)
    (hu : IsUnit (gramSegment t Z)) (hr : Both w (Ring.inverse (gramSegment t Z)) D) :
    Both w (rayOperator Z t) ((1+2*D)*raySlope (1+C) t) := by
  apply envelope_both (X:=rayOperator Z t) hc ht.1 (hx.mul hr hc hd hw hw hw hm)
  rw [ray_cancellation hu,sub_eq_add_neg]
  exact (identity_both hi).add hr.neg hw

theorem log_kernel_bound (hz : Z.PosSemidef) (hu : IsUnit Z)
    (hw : ∀ i j, 0 ≤ w i j) (hi : ∀ i, w i i=1) (hm : ∀ i j k, w i k ≤ w i j*w j k)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hx : Both w (Z-1) C)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, Both w (Ring.inverse (gramSegment t Z)) D) :
    Both w (gramLog Z) ((1+2*D)*Real.log (1+C)) := by
  have hp : 0 < 1+C := by positivity
  rw [←raySlope_integral hp,←intervalIntegral.integral_const_mul]
  exact integrated_both w (rayOperator Z) _ hw (ray_entry_cont hz hu)
    (continuousOn_const.mul (raySlope_cont hp))
    (fun _ ht => ray_weight ht hw hi hm hc hd hx (gram_segment_inverse hz hu ht).1 (hr _ ht))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.identity_both
#print axioms XuGap.MagneticGrid.SignedCell.ray_cancellation
#print axioms XuGap.MagneticGrid.SignedCell.ray_weight
#print axioms XuGap.MagneticGrid.SignedCell.log_kernel_bound
