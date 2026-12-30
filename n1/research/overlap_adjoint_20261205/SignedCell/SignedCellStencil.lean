import SignedCellTree
import SignedCellCoarse

/-!
# A translated box as a constant row times a diagonal Fourier multiplier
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

open Matrix UnitAddTorus
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open scoped Matrix.L2OpNorm

def boxMode (u : Digit L → Index) : Sym (Digit L) (Digit L) :=
  Matrix.diagonal fun j => mFourier (u j.1)

def boxWave (u : Digit L → Index) : Extension (Digit L) (Digit L) :=
  fun z => Matrix.diagonal fun j => charWeight (-u j.1) z

theorem diag_bound [Fintype I] [DecidableEq I] {g : I → ℂ} {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ i, ‖g i‖ ≤ C) : ‖Matrix.diagonal g‖ ≤ C := by
  refine schur_equal hc ?_ ?_
  · intro i
    simpa [Matrix.diagonal_apply,apply_ite norm,Finset.sum_ite_eq] using h i
  · intro i
    simpa [Matrix.diagonal_apply,apply_ite norm,Finset.sum_ite_eq'] using h i

theorem mode_strip {u : Digit L → Index} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ j, indexLength (u j) ≤ 8) :
    Strip (boxMode u) (boxWave u) c (Real.exp (8*c)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z _ i j
    by_cases h : i=j
    · subst j
      simpa only [boxWave,Matrix.diagonal_apply_eq,one_mul] using
        (wave_diff 1 (u i.1) z).differentiableAt
    · simp only [boxWave,Matrix.diagonal_apply_ne _ h]
      exact differentiableAt_const _
  · intro z r
    ext i j
    simp [boxWave,Matrix.diagonal_apply,charWeight_periodic]
  · intro x i j
    by_cases h : i=j
    · subst j
      simp only [boxMode,boxWave,Matrix.diagonal_apply_eq,real_char_eq,neg_neg,circleRep_right]
    · simp [boxMode,boxWave,h]
  · intro z hz
    apply diag_bound (Real.exp_pos _).le
    intro i
    exact (wave_weight (u i.1) hz).trans (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left (hu i.1) hc).trans_eq (mul_comm c 8)))

def shifted (u : Digit L → Index) (w : ℂ) : Sym Unit (Digit L) := box L w * boxMode u

def shiftedWave (u : Digit L → Index) (w : ℂ) : Extension Unit (Digit L) :=
  fun z => boxBlock L w * boxWave u z

theorem shifted_strip {u : Digit L → Index} {w : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ j, indexLength (u j) ≤ 8) (hw : (L:ℝ)^2*‖w‖ ≤ 1) :
    Strip (shifted u w) (shiftedWave u w) c (Real.exp (8*c)) :=
  ((box_strip hw c).mul (mode_strip hc hu) zero_le_one).mono (one_mul _).le

theorem shifted_entry (u : Digit L → Index) (w : ℂ) (i : Unit × Fin 4) (j : Digit L × Fin 4) :
    shifted u w i j = boxBlock L w i j • mFourier (u j.1) := by
  rw [shifted,boxMode,mul_diagonal,box,smul_mul_assoc,one_mul]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.boxMode
#print axioms XuGap.MagneticGrid.SignedCell.boxWave
#print axioms XuGap.MagneticGrid.SignedCell.diag_bound
#print axioms XuGap.MagneticGrid.SignedCell.mode_strip
#print axioms XuGap.MagneticGrid.SignedCell.shifted
#print axioms XuGap.MagneticGrid.SignedCell.shiftedWave
#print axioms XuGap.MagneticGrid.SignedCell.shifted_strip
#print axioms XuGap.MagneticGrid.SignedCell.shifted_entry

/-!
# Exact cell carries of the centered fourfold box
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

abbrev Triple (L : ℕ) := Digit L × Digit L × Digit L

def shiftOf (j : Triple L) : Index := fun μ =>
  (j.1 μ).val + (j.2.1 μ).val + (j.2.2 μ).val - 2*((L:ℤ)-1)

def carry (u : Index) (i : Digit L) : Index := fun μ =>
  -(((i μ).val-u μ)/(L:ℤ))

variable [NeZero L]

def offsetOf (u : Index) (i : Digit L) : Digit L := fun μ =>
  ⟨((((i μ).val:ℤ)-u μ)%L).toNat,by
    have hp : (0:ℤ) < L := by exact_mod_cast (NeZero.pos L)
    have hl := Int.emod_lt_of_pos (((i μ).val:ℤ)-u μ) hp
    omega⟩

theorem carry_read (u : Index) (i : Digit L) (μ : Fin 4) :
    (carry u i μ)*(L:ℤ)+(i μ).val = u μ + (offsetOf u i μ).val := by
  have hp : (0:ℤ) < L := by exact_mod_cast (NeZero.pos L)
  simp only [carry,offsetOf,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]
  rw [neg_mul,mul_comm]
  have h := Int.emod_add_ediv (((i μ).val:ℤ)-u μ) L
  omega

theorem offset_bijective (u : Index) :
    Function.Bijective (offsetOf (L:=L) u) := by
  apply (Finite.injective_iff_bijective).mp
  intro i j he
  funext μ
  exact (digit_unique (show carry u i μ * L + (i μ).val = carry u j μ * L + (j μ).val by
    rw [carry_read,carry_read,he])).1

theorem carry_bound (j : Triple L) (i : Digit L) (μ : Fin 4) :
    -2 ≤ carry (shiftOf j) i μ ∧ carry (shiftOf j) i μ ≤ 2 := by
  have hp : (0:ℤ) < L := by exact_mod_cast (NeZero.pos L)
  have h1 := (j.1 μ).isLt
  have h2 := (j.2.1 μ).isLt
  have h3 := (j.2.2 μ).isLt
  have h4 := (i μ).isLt
  let z : ℤ := (i μ).val - shiftOf j μ
  have hu : z/(L:ℤ) < 3 := (Int.ediv_lt_iff_lt_mul hp).mpr (by unfold z shiftOf; omega)
  have hd : -2 ≤ z/(L:ℤ) := (Int.le_ediv_iff_mul_le hp).mpr (by unfold z shiftOf; omega)
  change -2 ≤ -(z/L) ∧ -(z/L) ≤ 2
  omega

theorem carry_length (j : Triple L) (i : Digit L) : indexLength (carry (shiftOf j) i) ≤ 8 := by
  have he (μ : Fin 4) : |(carry (shiftOf j) i μ:ℝ)| ≤ 2 := by
    exact abs_le.mpr (by exact_mod_cast carry_bound j i μ)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun μ _ => he μ)).trans_eq (by norm_num)

theorem fine_shift (u : Index) (i : Digit L) :
    jump (anchor L) (digits L) () i (carry u i) =
      u + jump (anchor L) (digits L) () (offsetOf u i) 0 := by
  funext μ
  simpa [jump,digits,anchor] using carry_read u i μ

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Triple
#print axioms XuGap.MagneticGrid.SignedCell.shiftOf
#print axioms XuGap.MagneticGrid.SignedCell.carry
#print axioms XuGap.MagneticGrid.SignedCell.offsetOf
#print axioms XuGap.MagneticGrid.SignedCell.carry_read
#print axioms XuGap.MagneticGrid.SignedCell.offset_bijective
#print axioms XuGap.MagneticGrid.SignedCell.carry_bound
#print axioms XuGap.MagneticGrid.SignedCell.carry_length
#print axioms XuGap.MagneticGrid.SignedCell.fine_shift

/-!
# Uniform holomorphic continuation of the fourfold centered row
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

open Matrix UnitAddTorus
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open scoped Matrix.L2OpNorm

theorem mean_strip [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [Nonempty K]
    {F : K → Sym I J} {f : K → Extension I J} {c D : ℝ}
    (h : ∀ k, Strip (F k) (f k) c D) :
    Strip ((Fintype.card K:ℂ)⁻¹ • ∑ k, F k)
      (fun z => (Fintype.card K:ℂ)⁻¹ • ∑ k, f k z) c D := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro z hz i j
    simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
    exact (DifferentiableAt.sum (A:=fun k p => f k p i j)
      (fun k _ => (h k).regular z hz i j)).const_mul _
  · intro z r
    exact congrArg ((Fintype.card K:ℂ)⁻¹ • ·)
      (Finset.sum_congr rfl (fun k _ => (h k).periodic z r))
  · intro x i j
    simp only [Matrix.smul_apply,Matrix.sum_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply]
    exact congrArg ((Fintype.card K:ℂ)⁻¹ • ·)
      (Finset.sum_congr rfl (fun k _ => (h k).real x i j))
  · intro z hz
    have hK : (Fintype.card K:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K)).ne'
    refine (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => (h k).cap z hz))) (norm_nonneg _)).trans_eq ?_)
    rw [norm_inv,Complex.norm_natCast,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ←mul_assoc,inv_mul_cancel₀ hK,one_mul]

def smoothWeight (L : ℕ) : ℂ := ((1/Real.sqrt L/(L:ℝ)^2 : ℝ) : ℂ)

theorem smoothWeight_bound (L : ℕ) [NeZero L] : (L:ℝ)^2 * ‖smoothWeight L‖ ≤ 1 := by
  have hL : 1 ≤ (L:ℝ) := width
  have hp : 0 < (L:ℝ)^2 := zero_lt_one.trans_le (one_le_pow₀ hL)
  rw [smoothWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_div_cancel₀ _ hp.ne']
  exact div_le_self zero_le_one (by simpa using Real.sqrt_le_sqrt hL)

def smoothRow (L : ℕ) : Sym Unit (Digit L) :=
  (Fintype.card (Triple L):ℂ)⁻¹ • ∑ j : Triple L, shifted (carry (shiftOf j)) (smoothWeight L)

def smoothExtension (L : ℕ) : Extension Unit (Digit L) :=
  fun z => (Fintype.card (Triple L):ℂ)⁻¹ •
    ∑ j : Triple L, shiftedWave (carry (shiftOf j)) (smoothWeight L) z

theorem smooth_strip (L : ℕ) [NeZero L] {c : ℝ} (hc : 0 ≤ c) :
    Strip (smoothRow L) (smoothExtension L) c (Real.exp (8*c)) :=
  mean_strip (fun j : Triple L => shifted_strip hc (carry_length j) (smoothWeight_bound L))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.mean_strip
#print axioms XuGap.MagneticGrid.SignedCell.smoothWeight
#print axioms XuGap.MagneticGrid.SignedCell.smoothWeight_bound
#print axioms XuGap.MagneticGrid.SignedCell.smoothRow
#print axioms XuGap.MagneticGrid.SignedCell.smoothExtension
#print axioms XuGap.MagneticGrid.SignedCell.smooth_strip

/-!
# Exact coefficients of the unmeasured centered substitution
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

open Matrix UnitAddTorus
open XuGap.ActualNativeActualContour
open XuGap.ActualNativeTorusLift
open XuGap.ActualNativeHaarConvolution (coeffCLM coeffCLM_apply)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open scoped Matrix.L2OpNorm

open XuGap.ActualNativeBandHaar (basisSpin)

def prob (L : ℕ) (r : Index) (i : Digit L) : ℝ :=
  (Fintype.card (Triple L):ℝ)⁻¹ *
    ∑ j : Triple L, if r=carry (shiftOf j) i then (1:ℝ) else 0

theorem prob_nonneg (r : Index) (i : Digit L) : 0 ≤ prob L r i := by
  unfold prob
  positivity

theorem prob_le (r : Index) (i : Digit L) : prob L r i ≤ 1 := by
  unfold prob
  have h : (∑ j : Triple L, if r=carry (shiftOf j) i then (1:ℝ) else 0) ≤
      Fintype.card (Triple L) := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun j : Triple L => fun _ =>
      show (if r=carry (shiftOf j) i then (1:ℝ) else 0) ≤ 1 from by split <;> simp))
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans inv_mul_le_one

theorem prob_zero [NeZero L] (r : Index) (i : Digit L) (h : 8 < indexLength r) :
    prob L r i = 0 := by
  have e (j : Triple L) : r ≠ carry (shiftOf j) i :=
    fun h' => not_le.mpr h (h' ▸ carry_length j i)
  simp [prob,e]

theorem smooth_coeff (r : Index) (i : Digit L) :
    coeff (smoothRow L) r () i = ((prob L r i:ℂ)*smoothWeight L) • (1:SOp) := by
  apply operator_ext
  intro μ ν
  rw [coeff_entry,←coeffCLM_apply]
  simp only [smoothRow,Matrix.smul_apply,Matrix.sum_apply,shifted_entry,map_smul,
    map_sum,basis_coeff,smul_eq_mul,boxBlock]
  by_cases hm : μ=ν
  · subst ν
    simp [prob,entryCLM_apply,basisSpin,EuclideanSpace.single_apply,mul_ite,
      mul_assoc,Finset.sum_mul,ite_mul]
    left
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
  · simp [hm,Ne.symm hm,entryCLM_apply,basisSpin,EuclideanSpace.single_apply]

theorem smooth_support [NeZero L] (r : Index) (h : 8 < indexLength r) :
    coeff (smoothRow L) r = 0 := by
  ext ⟨⟩ i : 1
  rw [smooth_coeff,prob_zero r i h,Complex.ofReal_zero,zero_mul]
  exact zero_smul ℂ (1:SOp)

def cellSupport (L : ℕ) : Finset Index :=
  Finset.univ.image (fun s : Triple L × Digit L => carry (shiftOf s.1) s.2)

theorem prob_sum [NeZero L] (i : Digit L) :
    ∑ r ∈ cellSupport L, prob L r i = 1 := by
  have h (j : Triple L) : carry (shiftOf j) i ∈ cellSupport L :=
    Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩
  simp only [prob,←Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',h,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=Triple L)).ne')

theorem prob_outside (i : Digit L) {r : Index} (hr : r ∉ cellSupport L) :
    prob L r i = 0 := by
  have e (j : Triple L) : r ≠ carry (shiftOf j) i := by
    rintro rfl
    exact hr (Finset.mem_image.mpr ⟨(j,i),Finset.mem_univ _,rfl⟩)
  simp [prob,e]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.prob
#print axioms XuGap.MagneticGrid.SignedCell.prob_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.prob_le
#print axioms XuGap.MagneticGrid.SignedCell.prob_zero
#print axioms XuGap.MagneticGrid.SignedCell.smooth_coeff
#print axioms XuGap.MagneticGrid.SignedCell.smooth_support
#print axioms XuGap.MagneticGrid.SignedCell.cellSupport
#print axioms XuGap.MagneticGrid.SignedCell.prob_sum
#print axioms XuGap.MagneticGrid.SignedCell.prob_outside
