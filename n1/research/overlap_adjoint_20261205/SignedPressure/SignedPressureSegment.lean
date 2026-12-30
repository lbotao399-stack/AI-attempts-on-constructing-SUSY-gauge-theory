import FreeAngleFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The positive segment and its spectral floor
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

def rayValue (t x : ℝ) := t*x+(1-t)

def gramSegment {A : Type} [Add A] [One A] [SMul ℂ A] (t : ℝ) (X : A) : A :=
  (t:ℂ) • X + ((1-t:ℝ):ℂ) • (1:A)

theorem rayValue_pos (ht : t ∈ Set.Icc (0:ℝ) 1) {x : ℝ} (hx : 0 < x) :
    0 < rayValue t x := by
  rcases ht.1.eq_or_lt with h|h
  · rw [rayValue,←h]
    norm_num
  exact add_pos_of_pos_of_nonneg (mul_pos h hx) (sub_nonneg.mpr ht.2)

theorem rayValue_reciprocal (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : 1 ≤ B) {x : ℝ}
    (hx : 0 < x) (he : x⁻¹ ≤ B) : (rayValue t x)⁻¹ ≤ B := by
  rw [inv_le_iff_one_le_mul₀ hx] at he
  rw [inv_le_iff_one_le_mul₀ (rayValue_pos ht hx)]
  unfold rayValue
  nlinarith [mul_le_mul_of_nonneg_left he ht.1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2)]

theorem unit_eigen_pos (hz : Z.PosSemidef) (hu : IsUnit Z) (i : I) :
    0 < hz.1.eigenvalues i := by
  refine lt_of_le_of_ne (hz.eigenvalues_nonneg i) ?_
  intro he
  exact (spectrum.zero_not_mem_iff ℝ).mpr hu (he.symm ▸ hz.1.eigenvalues_mem_spectrum_real i)

theorem unit_eigen_lower (hz : Z.PosSemidef) (hu : IsUnit Z) (hb : ‖Ring.inverse Z‖ ≤ B) (i : I) :
    (hz.1.eigenvalues i)⁻¹ ≤ B := by
  letI : Nonempty I := ⟨i⟩
  have h : (hz.1.eigenvalues i)⁻¹ ∈ spectrum ℝ (Ring.inverse Z) := by
    have hi : hz.1.eigenvalues i ∈ spectrum ℝ (hu.unit : Matrix I I ℂ) :=
      hz.1.eigenvalues_mem_spectrum_real i
    have hi' := (spectrum.inv₀_mem_iff (a:=hu.unit) (r:=(hz.1.eigenvalues i)⁻¹)).mp (by
      simpa only [inv_inv] using hi)
    have he : Ring.inverse Z = (↑hu.unit⁻¹ : Matrix I I ℂ) := by
      exact Ring.inverse_unit hu.unit
    rwa [he]
  have ha := (spectrum.norm_le_norm_of_mem h).trans hb
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (unit_eigen_pos hz hu i))] at ha
  exact ha

omit [Fintype I] in
theorem gramSegment_eq (Z : Matrix I I ℂ) (t : ℝ) :
    gramSegment t Z = 1+(t:ℂ) • (Z-1) := by
  rw [gramSegment,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,smul_sub]
  abel

theorem rayValue_spectral (hu : U*Uᴴ=1) (d : I → ℝ)
    (he : Z=U*Matrix.diagonal (fun i => (d i:ℂ))*Uᴴ) (t : ℝ) :
    gramSegment t Z=U*Matrix.diagonal (fun i => (rayValue t (d i):ℂ))*Uᴴ := by
  have hd : Matrix.diagonal (fun i => (rayValue t (d i):ℂ)) =
      (t:ℂ) • Matrix.diagonal (fun i => (d i:ℂ)) + ((1-t:ℝ):ℂ) • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases h : i=j
    · subst j; simp [rayValue,Matrix.one_apply]
    · simp [h,Matrix.one_apply]
  rw [gramSegment,hd,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_one,hu,he]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.rayValue
#print axioms XuGap.MagneticGrid.SignedCell.gramSegment
#print axioms XuGap.MagneticGrid.SignedCell.rayValue_pos
#print axioms XuGap.MagneticGrid.SignedCell.rayValue_reciprocal
#print axioms XuGap.MagneticGrid.SignedCell.unit_eigen_pos
#print axioms XuGap.MagneticGrid.SignedCell.unit_eigen_lower
#print axioms XuGap.MagneticGrid.SignedCell.gramSegment_eq
#print axioms XuGap.MagneticGrid.SignedCell.rayValue_spectral

/-!
# Exact inverse and uniform norm along the full real segment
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

theorem spectral_product (hu : Uᴴ*U=1) (d f : I → ℂ) :
    (U*Matrix.diagonal d*Uᴴ)*(U*Matrix.diagonal f*Uᴴ) =
      U*Matrix.diagonal (fun i => d i * f i)*Uᴴ := by
  calc
    _ = U*Matrix.diagonal d*(Uᴴ*U)*Matrix.diagonal f*Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu,Matrix.mul_one,Matrix.mul_assoc U,diagonal_mul_diagonal]

theorem spectral_op_bound (hu : Uᴴ*U=1) (d : I → ℂ) (hb : 0 ≤ B)
    (h : ∀ i, ‖d i‖ ≤ B) : ‖U * Matrix.diagonal d * Uᴴ‖ ≤ B := by
  have hr := unitary_bound U hu
  have hd : ‖Matrix.diagonal d‖ ≤ B := by
    apply schur_equal hb
    · intro i
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun j _ hj => by rw [diagonal_apply_ne _ hj.symm,norm_zero]),diagonal_apply_eq]
      exact h i
    · intro j
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
        (fun i _ hi => by rw [diagonal_apply_ne _ hi,norm_zero]),diagonal_apply_eq]
      exact h j
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans
    ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hd))

theorem spectral_inverse (hu : Uᴴ*U=1) (hv : U*Uᴴ=1) (d : I → ℂ)
    (hd : ∀ i, d i ≠ 0) (he : Z=U*Matrix.diagonal d*Uᴴ) :
    IsUnit Z ∧ Ring.inverse Z=U*Matrix.diagonal (fun i => (d i)⁻¹)*Uᴴ := by
  apply inverse_from_right
  rw [he,spectral_product hu]
  simp only [mul_inv_cancel₀ (hd _),Matrix.diagonal_one,Matrix.mul_one,hv]

theorem gram_segment_inverse (hz : Z.PosSemidef) (hu : IsUnit Z) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let V : Matrix I I ℂ := hz.1.eigenvectorUnitary
    IsUnit (gramSegment t Z) ∧ Ring.inverse (gramSegment t Z) =
      V*Matrix.diagonal (fun i => ((rayValue t (hz.1.eigenvalues i):ℂ))⁻¹)*Vᴴ := by
  intro V
  exact spectral_inverse hz.1.eigenvectorUnitary.property.1 hz.1.eigenvectorUnitary.property.2 _
    (fun i => Complex.ofReal_ne_zero.mpr (rayValue_pos ht (unit_eigen_pos hz hu i)).ne')
    (rayValue_spectral (U:=V) hz.1.eigenvectorUnitary.property.2 hz.1.eigenvalues hz.1.spectral_theorem t)

theorem gram_segment_bound (hz : Z.PosSemidef) (hu : IsUnit Z)
    (hb : 1 ≤ B) (hn : ‖Ring.inverse Z‖ ≤ B) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsUnit (gramSegment t Z) ∧ ‖Ring.inverse (gramSegment t Z)‖ ≤ B := by
  obtain ⟨hs,he⟩ := gram_segment_inverse hz hu ht
  refine ⟨hs,?_⟩
  rw [he]
  apply spectral_op_bound hz.1.eigenvectorUnitary.property.1 _ (zero_le_one.trans hb)
  intro i
  have hi := unit_eigen_pos hz hu i
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (rayValue_pos ht hi)]
  exact rayValue_reciprocal ht hb hi (unit_eigen_lower hz hu hn i)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.spectral_product
#print axioms XuGap.MagneticGrid.SignedCell.spectral_op_bound
#print axioms XuGap.MagneticGrid.SignedCell.spectral_inverse
#print axioms XuGap.MagneticGrid.SignedCell.gram_segment_inverse
#print axioms XuGap.MagneticGrid.SignedCell.gram_segment_bound

/-!
# The scalar logarithm with its exact integral, including the endpoints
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
def raySlope (x t : ℝ) := (x-1)/rayValue t x

theorem raySlope_cont {x : ℝ} (hx : 0 < x) :
    ContinuousOn (raySlope x) (Set.Icc 0 1) := by
  exact continuousOn_const.div ((continuousOn_id.mul continuousOn_const).add
    (continuousOn_const.sub continuousOn_id)) (fun _ ht => (rayValue_pos ht hx).ne')

theorem raySlope_integral {x : ℝ} (hx : 0 < x) :
    (∫ t in (0:ℝ)..1, raySlope x t) = Real.log x := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun s => Real.log (rayValue s x)) (raySlope x t) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have h : HasDerivAt (fun s => rayValue s x) (x-1) t := by
      simpa only [rayValue,id_eq,one_mul,zero_add,sub_eq_add_neg] using
        (((hasDerivAt_id t).mul_const x).add ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)))
    exact h.log (rayValue_pos ht hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((raySlope_cont hx).intervalIntegrable_of_Icc zero_le_one)]
  simp [rayValue]

theorem raySlope_complex {x : ℝ} (hx : 0 < x) :
    (∫ t in (0:ℝ)..1, (raySlope x t:ℂ)) = (Real.log x:ℂ) := by
  rw [intervalIntegral.integral_ofReal,raySlope_integral hx]

theorem raySlope_column {x : ℝ} (hx : 0 < x) (v w : ℂ) :
    ContinuousOn (fun t => v*(raySlope x t:ℂ)*w) (Set.Icc 0 1) :=
  (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (raySlope_cont hx))).mul continuousOn_const

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.raySlope
#print axioms XuGap.MagneticGrid.SignedCell.raySlope_cont
#print axioms XuGap.MagneticGrid.SignedCell.raySlope_integral
#print axioms XuGap.MagneticGrid.SignedCell.raySlope_complex
#print axioms XuGap.MagneticGrid.SignedCell.raySlope_column
