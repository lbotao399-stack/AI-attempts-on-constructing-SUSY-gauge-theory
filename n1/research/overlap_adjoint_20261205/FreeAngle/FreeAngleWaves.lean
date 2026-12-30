import FreeAngleAlias

/-!
# Plane waves with the exact carry and winding convention
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open UnitAddTorus
open XuGap.ActualNativeTorusLift (circleMap Torus)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeActualContour (charWeight charWeight_periodic)

def torusPoint (p : Momentum) := circleMap (fun i => p i/(2*Real.pi))
def plane (p : Momentum) (r : Index) : ℂ := mFourier r (torusPoint p)
def digitPoint {L : ℕ} (i : Digit L) : Index := fun μ => (i μ).val
def stride (L : ℕ) (r : Index) : Index := fun μ => r μ * (L:ℤ)

theorem plane_exp (p : Momentum) (r : Index) :
    plane p r = ∏ μ, Complex.exp ((r μ:ℂ) * (p μ:ℂ) * Complex.I) := by
  change (∏ μ, fourier (r μ) ((p μ/(2*Real.pi):ℝ):UnitAddCircle)) = _
  apply Finset.prod_congr rfl
  intro μ _
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

theorem plane_add (p : Momentum) (r s : Index) : plane p (r+s) = plane p r * plane p s :=
  mFourier_add

theorem plane_zero (p : Momentum) : plane p 0 = 1 := by rw [plane,mFourier_zero]; rfl

theorem plane_star (p : Momentum) (r : Index) : star (plane p r) = plane p (-r) :=
  mFourier_neg.symm

theorem plane_unit (p : Momentum) (r : Index) : star (plane p r) * plane p r = 1 := by
  rw [plane_star,←plane_add,neg_add_cancel,plane_zero]

theorem plane_period (p : Momentum) (n r : Index) :
    plane (fun μ => p μ + (n μ:ℝ)*(2*Real.pi)) r = plane p r := by
  rw [plane_exp,plane_exp]
  refine Finset.prod_congr rfl fun μ _ => ?_
  push_cast
  rw [show (r μ:ℂ) * ((p μ:ℂ)+(n μ:ℂ)*(2*(Real.pi:ℂ))) * Complex.I =
    (r μ:ℂ)*(p μ:ℂ)*Complex.I + ((r μ*n μ:ℤ):ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,
    Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem plane_multiply (L : ℕ) (p : Momentum) (r : Index) :
    plane p (stride L r) = plane (fun μ => (L:ℝ)*p μ) r := by
  rw [plane_exp,plane_exp]
  refine Finset.prod_congr rfl fun μ _ => ?_
  unfold stride
  push_cast
  ring_nf

theorem plane_alias (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) (r : Index) :
    plane (aliasPoint l p j) (stride (oddSide l) r) = plane p r := by
  have hn : (oddSide l:ℝ) ≠ 0 := by unfold oddSide; positivity
  rw [plane_multiply]
  have he : (fun μ => (oddSide l:ℝ)*aliasPoint l p j μ) =
      (fun μ => p μ + (label l j μ:ℝ)*(2*Real.pi)) := by
    funext μ
    rw [aliasPoint,aliasArg,mul_div_cancel₀ _ hn,mul_comm (label l j μ:ℝ)]
  rw [he,plane_period]

theorem plane_carry (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) (u : Index)
    (i : Digit (oddSide l)) :
    plane p (carry u i) * plane (aliasPoint l p j) (digitPoint i) =
      plane (aliasPoint l p j) u * plane (aliasPoint l p j) (digitPoint (offsetOf u i)) := by
  have he : stride (oddSide l) (carry u i) + digitPoint i = u + digitPoint (offsetOf u i) :=
    funext (carry_read u i)
  rw [←plane_alias l p j,←plane_add,←plane_add,he]

theorem plane_jump (l : ℕ) (p : Momentum) (j i h : Digit (oddSide l)) (r : Index) :
    plane p r * plane (aliasPoint l p j) (digitPoint h) =
      plane (aliasPoint l p j) (digitPoint i) *
      plane (aliasPoint l p j) (jump (digits _) (digits _) i h r) := by
  have he : stride (oddSide l) r + digitPoint h =
      digitPoint i + jump (digits _) (digits _) i h r := by
    funext μ
    simp only [stride,digitPoint,jump,digits,id_eq,Pi.add_apply]
    abel
  rw [←plane_alias l p j,←plane_add,←plane_add,he]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.torusPoint
#print axioms XuGap.MagneticGrid.SignedCell.plane
#print axioms XuGap.MagneticGrid.SignedCell.digitPoint
#print axioms XuGap.MagneticGrid.SignedCell.stride
#print axioms XuGap.MagneticGrid.SignedCell.plane_exp
#print axioms XuGap.MagneticGrid.SignedCell.plane_add
#print axioms XuGap.MagneticGrid.SignedCell.plane_zero
#print axioms XuGap.MagneticGrid.SignedCell.plane_star
#print axioms XuGap.MagneticGrid.SignedCell.plane_unit
#print axioms XuGap.MagneticGrid.SignedCell.plane_period
#print axioms XuGap.MagneticGrid.SignedCell.plane_multiply
#print axioms XuGap.MagneticGrid.SignedCell.plane_alias
#print axioms XuGap.MagneticGrid.SignedCell.plane_carry
#print axioms XuGap.MagneticGrid.SignedCell.plane_jump

/-!
# Orthogonality of the shifted plane waves on the exact cell
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open UnitAddTorus
open XuGap.ActualNativeTorusLift (circleMap Torus)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeActualContour (charWeight charWeight_periodic)

theorem plane_axis (p : Momentum) (μ : Fin 4) :
    plane p (Pi.single μ 1) = Complex.exp (p μ * Complex.I) := by
  rw [plane_exp,Finset.prod_eq_single_of_mem μ (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi]
    simp

theorem alias_separate (l : ℕ) (p : Momentum) (j h : Digit (oddSide l))
    (he : ∀ n : Index, plane (aliasPoint l p j) n = plane (aliasPoint l p h) n) : j = h := by
  have hL : (oddSide l:ℝ) ≠ 0 := by unfold oddSide; positivity
  funext μ
  have hh := he (Pi.single μ 1)
  rw [plane_axis,plane_axis,Complex.exp_eq_exp_iff_exists_int] at hh
  obtain ⟨n,hn⟩ := hh
  have hx := congrArg Complex.im hn
  norm_num at hx
  unfold aliasPoint aliasArg label at hx
  push_cast at hx
  field_simp at hx
  have hy : (0:ℝ) * oddSide l + (j μ).val = (n:ℝ)*oddSide l + (h μ).val := by
    apply mul_left_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity)
    unfold oddSide
    push_cast
    linear_combination hx
  have hz : (0:ℤ)*oddSide l+(j μ).val = n*oddSide l+(h μ).val := by exact_mod_cast hy
  exact (digit_unique hz).1

def planePair (l : ℕ) (p : Momentum) (j h i : Digit (oddSide l)) :=
  star (plane (aliasPoint l p j) (digitPoint i)) * plane (aliasPoint l p h) (digitPoint i)

theorem planePair_shift (l : ℕ) (p : Momentum) (j h i : Digit (oddSide l)) (u : Index) :
    planePair l p j h i =
      star (plane (aliasPoint l p j) u) * plane (aliasPoint l p h) u *
        planePair l p j h (offsetOf u i) := by
  calc
    _ = star (plane p (carry u i) * plane (aliasPoint l p j) (digitPoint i)) *
        (plane p (carry u i) * plane (aliasPoint l p h) (digitPoint i)) := by
      rw [star_mul,←mul_assoc,mul_assoc _ (star (plane p _)),plane_unit,mul_one]
      rfl
    _ = _ := by
      rw [plane_carry,plane_carry,star_mul]
      unfold planePair
      ring

theorem planePair_sum (l : ℕ) (p : Momentum) (j h : Digit (oddSide l)) (hne : j≠h) :
    ∑ i, planePair l p j h i = 0 := by
  by_contra hn
  apply hne
  apply alias_separate l p
  intro n
  have he : ∑ i, planePair l p j h i =
      star (plane (aliasPoint l p j) n) * plane (aliasPoint l p h) n *
      ∑ i, planePair l p j h i := by
    let e := Equiv.ofBijective _ (offset_bijective (L:=oddSide l) n)
    nth_rw 2 [←e.sum_comp (planePair l p j h)]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => planePair_shift _ _ _ _ i _
  have hm := mul_right_cancel₀ hn ((one_mul _).trans he)
  have hx := plane_unit (aliasPoint l p j) n
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hx.trans_ne one_ne_zero)) (hx.trans hm)

def planeBasis (l : ℕ) (p : Momentum) : Matrix (Digit (oddSide l)) (Digit (oddSide l)) ℂ :=
  fun i j => ((oddSide l:ℂ)^2)⁻¹ * plane (aliasPoint l p j) (digitPoint i)

theorem planeBasis_unit (l : ℕ) (p : Momentum) :
    (planeBasis l p)ᴴ * planeBasis l p = 1 := by
  have hL : (oddSide l:ℂ) ≠ 0 := by exact_mod_cast (show oddSide l ≠ 0 by unfold oddSide; omega)
  ext j h
  rw [Matrix.mul_apply,Matrix.one_apply]
  have he (i : Digit (oddSide l)) :
      (planeBasis l p)ᴴ j i * planeBasis l p i h =
      ((oddSide l:ℂ)^4)⁻¹ * planePair l p j h i := by
    simp only [Matrix.conjTranspose_apply,planeBasis,planePair]
    simp only [star_mul,star_inv₀,star_pow,star_natCast]
    ring
  simp only [he,←Finset.mul_sum]
  by_cases hj : j=h
  · subst h
    simp only [planePair,plane_unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Digit,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,if_pos rfl]
    exact inv_mul_cancel₀ (pow_ne_zero _ hL)
  · rw [planePair_sum _ _ _ _ hj,mul_zero,if_neg hj]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.plane_axis
#print axioms XuGap.MagneticGrid.SignedCell.alias_separate
#print axioms XuGap.MagneticGrid.SignedCell.planePair
#print axioms XuGap.MagneticGrid.SignedCell.planePair_shift
#print axioms XuGap.MagneticGrid.SignedCell.planePair_sum
#print axioms XuGap.MagneticGrid.SignedCell.planeBasis
#print axioms XuGap.MagneticGrid.SignedCell.planeBasis_unit

/-!
# Cell matrices with the four spin components in the native order
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix InnerProductSpace
open XuGap.MagneticSpin947
open XuGap.ActualNativeQColor (SOp)
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeActualSmoothBand947
open XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandAliasSum947
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.ActualNativeBandInvolution XuGap.ActualNativeBandSignHaar
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 150000

open Matrix
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply)
variable {I J K : Type}

def scalarLift (A : Matrix I J ℂ) : Matrix (I × Fin 4) (J × Fin 4) ℂ :=
  fun i j => if i.2=j.2 then A i.1 j.1 else 0

def spinDiagonal [DecidableEq I] (T : I → SOp) : Matrix (I × Fin 4) (I × Fin 4) ℂ :=
  fun i j => if i.1=j.1 then entryCLM i.2 j.2 (T j.1) else 0

theorem scalarLift_star (A : Matrix I J ℂ) : (scalarLift A)ᴴ = scalarLift Aᴴ := by
  ext ⟨i,μ⟩ ⟨j,ν⟩
  by_cases e : μ=ν <;> simp [scalarLift,e,Ne.symm]

theorem scalarLift_one [DecidableEq I] : scalarLift (1 : Matrix I I ℂ) = 1 := by
  ext ⟨i,μ⟩ ⟨j,ν⟩
  by_cases h : μ=ν <;> simp [scalarLift,Matrix.one_apply,h]

theorem scalarLift_mul [Fintype J] (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    scalarLift A * scalarLift B = scalarLift (A*B) := by
  ext ⟨i,μ⟩ ⟨h,ν⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [scalarLift,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  by_cases e : μ=ν <;> simp [e,Matrix.mul_apply]

theorem scalar_right [Fintype J] (B : Matrix (I × Fin 4) (J × Fin 4) ℂ)
    (A : Matrix J K ℂ) (i : I × Fin 4) (j : K × Fin 4) :
    (B * scalarLift A) i j = ∑ h, B i (h,j.2) * A h j.1 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [scalarLift,mul_ite,Finset.sum_ite_eq']

theorem scalar_diag [Fintype J] [DecidableEq J] (A : Matrix I J ℂ) (T : J → SOp)
    (i : I × Fin 4) (j : J × Fin 4) :
    (scalarLift A * spinDiagonal T) i j = A i.1 j.1 * entryCLM i.2 j.2 (T j.1) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [scalarLift,spinDiagonal,ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']

theorem spinDiagonal_one [DecidableEq J] : spinDiagonal (fun _ : J => (1 : SOp)) = 1 := by
  ext ⟨i,μ⟩ ⟨j,ν⟩
  by_cases h : i=j <;> by_cases e : μ=ν <;>
    simp [spinDiagonal,entryCLM_apply,basisSpin,EuclideanSpace.single_apply,Matrix.one_apply,h,e,eq_comm]

theorem spinDiagonal_sub [DecidableEq J] (S T : J → SOp) :
    spinDiagonal (fun j => S j - T j) = spinDiagonal S - spinDiagonal T := by
  ext i j
  simp only [spinDiagonal,map_sub,Matrix.sub_apply]
  split <;> simp

theorem spinDiagonal_smul [DecidableEq J] (z : ℂ) (T : J → SOp) :
    spinDiagonal (fun j => z • T j) = z • spinDiagonal T := by
  ext i j
  simp only [spinDiagonal,map_smul,Matrix.smul_apply]
  split <;> simp

theorem spinDiagonal_hermitian [DecidableEq J] (T : J → SOp)
    (h : ∀ j v w, ⟪T j v,w⟫_ℂ = ⟪v,T j w⟫_ℂ) :
    (spinDiagonal T)ᴴ = spinDiagonal T := by
  ext ⟨i,μ⟩ ⟨j,ν⟩
  by_cases e : i=j
  · subst j
    have he := h i (basisSpin μ) (basisSpin ν)
    simp only [spinDiagonal,Matrix.conjTranspose_apply,if_pos rfl,entryCLM_apply]
    simpa [basisSpin,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      Complex.star_def] using he
  · simp [spinDiagonal,e,Ne.symm e]

def cellWaves (l : ℕ) (p : Momentum) := scalarLift (planeBasis l p)

theorem waves_left (l : ℕ) (p : Momentum) : (cellWaves l p)ᴴ * cellWaves l p = 1 := by
  rw [cellWaves,scalarLift_star,scalarLift_mul,planeBasis_unit,scalarLift_one]

theorem waves_right (l : ℕ) (p : Momentum) : cellWaves l p * (cellWaves l p)ᴴ = 1 :=
  Matrix.mul_eq_one_comm.mp (waves_left l p)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.scalarLift
#print axioms XuGap.MagneticGrid.SignedCell.spinDiagonal
#print axioms XuGap.MagneticGrid.SignedCell.scalarLift_star
#print axioms XuGap.MagneticGrid.SignedCell.scalarLift_one
#print axioms XuGap.MagneticGrid.SignedCell.scalarLift_mul
#print axioms XuGap.MagneticGrid.SignedCell.scalar_right
#print axioms XuGap.MagneticGrid.SignedCell.scalar_diag
#print axioms XuGap.MagneticGrid.SignedCell.spinDiagonal_one
#print axioms XuGap.MagneticGrid.SignedCell.spinDiagonal_sub
#print axioms XuGap.MagneticGrid.SignedCell.spinDiagonal_smul
#print axioms XuGap.MagneticGrid.SignedCell.spinDiagonal_hermitian
#print axioms XuGap.MagneticGrid.SignedCell.cellWaves
#print axioms XuGap.MagneticGrid.SignedCell.waves_left
#print axioms XuGap.MagneticGrid.SignedCell.waves_right
