import FreeAngleWaves
import FreeAngleSpin

/-!
# Evaluation of the original native Haar series in a plane-wave column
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

open Matrix
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply)
variable {I J K : Type}

open XuGap.ActualNativeBandSignConvolution (QOp QOp_entry QOp_summable)
open XuGap.ActualNativePhysicalSignDefect (nativeRate_nonneg)

theorem point_series {X : Index → SOp} (h : Summable fun r => ‖X r‖)
    (μ ν : Fin 4) (p : Momentum) :
    synth (fun r => entryCLM μ ν (X r)) (torusPoint p) =
      ∑' r, entryCLM μ ν (X r) * plane p r := by
  exact ((ContinuousMap.evalCLM ℂ (torusPoint p)).hasSum
    (synth_sum (spin_summable h μ ν))).tsum_eq.symm

theorem native_series (k : ℕ) (μ ν : Fin 4) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    HasSum (fun r => entryCLM μ ν (QOp k r) * plane p r)
      (entryCLM μ ν (realBandSign k p)) := by
  have h := hasSum_mFourier_series_apply_of_summable (Summable.of_norm
    (Q_entry_summable k μ ν)) (torusPoint p)
  rw [entryCLM_apply,←signHaar_real _ _ _ _ hp]
  simp only [QOp_entry,plane]
  exact h

theorem coarse_sign (k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (assemble (reduced k)) (torusPoint p) =
      spinDiagonal (fun _ : Unit => realBandSign k p) := by
  ext ⟨⟨⟩,μ⟩ ⟨⟨⟩,ν⟩
  change synth (fun r => entryCLM μ ν (QOp k r)) (torusPoint p) =
    if ()=() then entryCLM μ ν (realBandSign k p) else 0
  rw [if_pos rfl,point_series (QOp_summable k)]
  exact (native_series k μ ν p hp).tsum_eq

theorem wave_samples (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi)
    (i j : Digit (oddSide l)) (μ ν : Fin 4) :
    ∑ h, atPoint (assemble (samples (oddSide l) k)) (torusPoint p) (i,μ) (h,ν) *
      planeBasis l p h j =
    planeBasis l p i j * entryCLM μ ν (realBandSign k (aliasPoint l p j)) := by
  let q := aliasPoint l p j
  let f := fun r => entryCLM μ ν (QOp k r) * plane q r
  have hs : HasSum f (entryCLM μ ν (realBandSign k q)) := native_series k μ ν q (alias_cube l p hp j)
  have hu : Summable (fun x => f (displacements i x)) := (displacements i).summable_iff.mpr hs.summable
  have hsum : ∑ h, ∑' r, f (displacements i (h,r)) = entryCLM μ ν (realBandSign k q) := by
    rw [←tsum_fintype,←hu.tsum_prod,(displacements i).tsum_eq f,hs.tsum_eq]
  rw [←hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have hh := bill_summable nativeRate_nonneg ((samples_row k i).1 h)
  change synth (fun r => entryCLM μ ν (samples (oddSide l) k r i h)) (torusPoint p) *
    planeBasis l p h j = _
  rw [point_series hh,←tsum_mul_right,←tsum_mul_left]
  apply tsum_congr
  intro r
  have he := plane_jump l p j i h r
  change entryCLM μ ν (samples (oddSide l) k r i h) * plane p r *
    (((oddSide l:ℂ)^2)⁻¹ * plane q (digitPoint h)) =
    ((oddSide l:ℂ)^2)⁻¹ * plane q (digitPoint i) *
      (entryCLM μ ν (samples (oddSide l) k r i h) * plane q (jump (digits _) (digits _) i h r))
  unfold q
  linear_combination entryCLM μ ν (samples (oddSide l) k r i h) * ((oddSide l:ℂ)^2)⁻¹ * he

theorem fine_sign (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (assemble (samples (oddSide l) k)) (torusPoint p) * cellWaves l p =
      cellWaves l p * spinDiagonal (fun j => realBandSign k (aliasPoint l p j)) := by
  ext ⟨i,μ⟩ ⟨j,ν⟩
  rw [cellWaves,scalar_right,scalar_diag]
  exact wave_samples l k p hp i j μ ν

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.point_series
#print axioms XuGap.MagneticGrid.SignedCell.native_series
#print axioms XuGap.MagneticGrid.SignedCell.coarse_sign
#print axioms XuGap.MagneticGrid.SignedCell.wave_samples
#print axioms XuGap.MagneticGrid.SignedCell.fine_sign

/-!
# Diagonalization of both occupied signs on the actual cell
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

open Matrix
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply)
variable {I J K : Type}

theorem point_smul (z : ℂ) (F : Sym I J) (x : Torus) :
    atPoint (z • F) x = z • atPoint F x := rfl
theorem point_plus (F G : Sym I J) (x : Torus) :
    atPoint (F+G) x = atPoint F x + atPoint G x := rfl
theorem point_sub (F G : Sym I J) (x : Torus) :
    atPoint (F-G) x = atPoint F x - atPoint G x := rfl
theorem point_zero (I J : Type) (x : Torus) : atPoint (0 : Sym I J) x = 0 := rfl

theorem point_negative [DecidableEq J] (Q : J → SOp) :
    spinDiagonal (fun j => negativePart (Q j)) = (1/2:ℂ) • (1-spinDiagonal Q) := by
  unfold negativePart
  rw [spinDiagonal_smul,spinDiagonal_sub,spinDiagonal_one]

theorem point_vacant [DecidableEq J] (Q : J → SOp) :
    spinDiagonal (fun j => negativePart (-Q j)) = (1/2:ℂ) • (1+spinDiagonal Q) := by
  rw [point_negative]
  have he : spinDiagonal (fun j => -Q j) = -spinDiagonal Q := by
    ext i j
    simp only [spinDiagonal,map_neg,Matrix.neg_apply]
    split <;> simp
  rw [he,sub_neg_eq_add]

theorem fine_diagonal (l k : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (fineBand (oddSide l) k) (torusPoint p) * cellWaves l p =
      cellWaves l p * spinDiagonal (fun j => filled k (aliasPoint l p j)) := by
  rw [fineBand,point_smul,point_sub,atPoint_one,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,
    fine_sign _ _ _ hp]
  unfold filled
  rw [point_negative,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one]

theorem coarse_diagonal (K : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (coarseBand K) (torusPoint p) = spinDiagonal (fun _ : Unit => vacant K p) := by
  rw [coarseBand,point_smul,point_plus,atPoint_one,coarse_sign K _ hp]
  unfold vacant
  rw [point_vacant]

theorem native_self [DecidableEq J] (k : ℕ) (q : J → Momentum) :
    (spinDiagonal (fun j => realBandSign k (q j)))ᴴ = spinDiagonal (fun j => realBandSign k (q j)) :=
  spinDiagonal_hermitian _ (fun _ => realBandSign_hermitian _ _)

theorem filled_self [DecidableEq J] (k : ℕ) (q : J → Momentum) :
    (spinDiagonal (fun j => filled k (q j)))ᴴ = spinDiagonal (fun j => filled k (q j)) := by
  unfold filled
  rw [point_negative,conjTranspose_smul,conjTranspose_sub,conjTranspose_one,native_self]
  norm_num

theorem vacant_self [DecidableEq J] (k : ℕ) (q : J → Momentum) :
    (spinDiagonal (fun j => vacant k (q j)))ᴴ = spinDiagonal (fun j => vacant k (q j)) := by
  unfold vacant
  rw [point_vacant,conjTranspose_smul,conjTranspose_add,conjTranspose_one,native_self]
  norm_num

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.point_smul
#print axioms XuGap.MagneticGrid.SignedCell.point_plus
#print axioms XuGap.MagneticGrid.SignedCell.point_sub
#print axioms XuGap.MagneticGrid.SignedCell.point_zero
#print axioms XuGap.MagneticGrid.SignedCell.point_negative
#print axioms XuGap.MagneticGrid.SignedCell.point_vacant
#print axioms XuGap.MagneticGrid.SignedCell.fine_diagonal
#print axioms XuGap.MagneticGrid.SignedCell.coarse_diagonal
#print axioms XuGap.MagneticGrid.SignedCell.native_self
#print axioms XuGap.MagneticGrid.SignedCell.filled_self
#print axioms XuGap.MagneticGrid.SignedCell.vacant_self

/-!
# Exact evaluation of the centered box in four dimensions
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

open XuGap.NativeSmoothBandDirichlet947 XuGap.ActualNativeComplexFilled
open XuGap.ActualNativeComplexAlias

theorem center_polynomial (l : ℕ) (x : ℂ) :
    ∑ i ∈ Finset.range (oddSide l), Complex.exp (((i:ℂ)-l)*x*Complex.I) =
      1+2*(∑ i ∈ Finset.range l, Complex.cos (((i:ℂ)+1)*x)) := by
  induction l with
  | zero => simp [oddSide]
  | succ l ih =>
    rw [show oddSide (l+1) = oddSide l + 1 + 1 by unfold oddSide; omega,Finset.sum_range_succ,
      Finset.sum_range_succ']
    have h (i : ℕ) : ((i+1:ℕ):ℂ)-((l+1:ℕ):ℂ)=(i:ℂ)-l := by push_cast; ring
    have he : ((oddSide l+1:ℕ):ℂ)-((l+1:ℕ):ℂ) = (l:ℂ)+1 := by
      unfold oddSide
      push_cast
      ring
    simp only [h,he,ih,Nat.cast_zero,zero_sub]
    conv_rhs => rw [Finset.sum_range_succ]
    generalize ∑ i ∈ Finset.range l, Complex.cos (((i:ℂ)+1)*x) = c
    rw [Complex.cos]
    push_cast
    ring_nf

theorem axis_polynomial (l : ℕ) (x : ℝ) (hx : |x| ≤ Real.pi) :
    ∑ i : Fin (oddSide l), Complex.exp ((((i.val:ℤ)-l:ℤ):ℂ)*x*Complex.I) =
      (oddSide l:ℂ) * (boxFactor (oddSide l) x:ℂ) := by
  have he : (oddSide l:ℂ) ≠ 0 := by exact_mod_cast (show oddSide l ≠ 0 by unfold oddSide; omega)
  rw [←dirichletBox_eq l _ hx,←dirichlet_real,complexDirichletBox,mul_div_cancel₀ _ he]
  push_cast
  rw [Finset.sum_fin_eq_sum_range]
  refine Eq.trans ?_ (center_polynomial l x)
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]

theorem centered_sum (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    ∑ i : Digit (oddSide l), plane p (label l i) =
      (oddSide l:ℂ)^4 * (boxProduct (oddSide l) p:ℂ) := by
  simp only [plane_exp,label]
  rw [← Fintype.prod_sum (fun μ : Fin 4 => fun i : Fin (oddSide l) =>
    Complex.exp ((((i.val:ℤ)-l:ℤ):ℂ)*p μ*Complex.I))]
  simp only [fun μ => axis_polynomial l (p μ) (hp μ),Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,boxProduct,Complex.ofReal_prod]

theorem sum_carries (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) (u : Index) :
    ∑ i : Digit (oddSide l), plane p (carry u i) * plane (aliasPoint l p j) (digitPoint i) =
      plane (aliasPoint l p j) u *
      ∑ i : Digit (oddSide l), plane (aliasPoint l p j) (digitPoint i) := by
  let e := Equiv.ofBijective _ (offset_bijective (L:=oddSide l) u)
  rw [← e.sum_comp (fun i => plane (aliasPoint l p j) (digitPoint i)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => plane_carry l p j u i

theorem four_offsets (l : ℕ) (p : Momentum) (a : Triple (oddSide l))
    (i : Digit (oddSide l)) :
    plane p (shiftOf a) * plane p (digitPoint i) =
      plane p (label l a.1) * (plane p (label l a.2.1) *
      (plane p (label l a.2.2) * plane p (label l i))) := by
  have he : shiftOf a + digitPoint i =
      label l a.1 + (label l a.2.1 + (label l a.2.2 + label l i)) := by
    funext μ
    simp only [shiftOf,digitPoint,label,Pi.add_apply,oddSide]
    push_cast
    ring
  simp only [←plane_add,he]

theorem three_shifts_sum (l : ℕ) (p : Momentum) :
    ∑ a : Triple (oddSide l), plane p (shiftOf a) *
      ∑ i : Digit (oddSide l), plane p (digitPoint i) =
    (∑ i : Digit (oddSide l), plane p (label l i))^4 := by
  simp only [Finset.mul_sum,four_offsets l]
  simp only [Triple,Fintype.sum_prod_type,←Finset.mul_sum,←Finset.sum_mul]
  ring_nf

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.center_polynomial
#print axioms XuGap.MagneticGrid.SignedCell.axis_polynomial
#print axioms XuGap.MagneticGrid.SignedCell.centered_sum
#print axioms XuGap.MagneticGrid.SignedCell.sum_carries
#print axioms XuGap.MagneticGrid.SignedCell.four_offsets
#print axioms XuGap.MagneticGrid.SignedCell.three_shifts_sum

/-!
# Exact alias multipliers of the implemented fourfold row and its adjoint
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

open Matrix
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply)
variable {I J K : Type}

def rowPhase (l : ℕ) (p : Momentum) : Matrix Unit (Digit (oddSide l)) ℂ :=
  fun _ i => (Fintype.card (Triple (oddSide l)):ℂ)⁻¹ * smoothWeight (oddSide l) *
    ∑ a : Triple (oddSide l), plane p (carry (shiftOf a) i)

def modeRow (l : ℕ) (p : Momentum) : Matrix Unit (Digit (oddSide l)) ℂ :=
  fun _ j => coeffMode l p j

theorem point_smooth (l : ℕ) (p : Momentum) :
    atPoint (smoothRow (oddSide l)) (torusPoint p) = scalarLift (rowPhase l p) := by
  ext ⟨⟨⟩,μ⟩ ⟨j,ν⟩
  by_cases he : μ=ν
  · simp only [atPoint,smoothRow,Matrix.smul_apply,Matrix.sum_apply,ContinuousMap.smul_apply,
      ContinuousMap.sum_apply,shifted_entry,boxBlock,if_pos he,scalarLift,rowPhase,plane,smul_eq_mul,
      ←Finset.mul_sum,mul_assoc]
  · simp [atPoint,smoothRow,Matrix.sum_apply,ContinuousMap.sum_apply,shifted_entry,boxBlock,he,scalarLift]

theorem smooth_count (l : ℕ) :
    (Fintype.card (Triple (oddSide l)):ℂ) = (oddSide l:ℂ)^12 := by
  simp only [Triple,Digit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  ring

theorem phase_sum (l : ℕ) (p : Momentum) (j : Digit (oddSide l)) :
    (rowPhase l p * planeBasis l p) () j =
      ((oddSide l:ℂ)^12)⁻¹ * smoothWeight (oddSide l) * ((oddSide l:ℂ)^2)⁻¹ *
        (∑ i : Digit (oddSide l), plane (aliasPoint l p j) (label l i))^4 := by
  rw [Matrix.mul_apply,←three_shifts_sum]
  simp only [rowPhase,planeBasis,smooth_count,←sum_carries l p j]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_mul]
  ring

theorem phase_coeff (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    rowPhase l p * planeBasis l p = modeRow l p := by
  have hL : (oddSide l:ℂ) ≠ 0 := by exact_mod_cast (show oddSide l ≠ 0 by unfold oddSide; omega)
  ext ⟨⟩ j
  rw [phase_sum,centered_sum l _ (alias_cube l p hp j)]
  unfold modeRow coeffMode smoothWeight amplitude
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_inv,Complex.ofReal_mul]
  have he (x y z : ℂ) (hx : x ≠ 0) :
      (x^12)⁻¹ * (1/y/x^2) * (x^2)⁻¹ * (x^4*z)^4 = y⁻¹ * z^4 := by
    simp only [div_eq_mul_inv,one_mul]
    calc
      _ = ((x^16)⁻¹ * x^16) * (y⁻¹ * z^4) := by simp only [←inv_pow]; ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hx),one_mul]
  exact he _ _ _ hL

theorem smooth_aliases (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (smoothRow (oddSide l)) (torusPoint p) * cellWaves l p =
      scalarLift (modeRow l p) := by
  rw [point_smooth,cellWaves,scalarLift_mul,phase_coeff l p hp]

theorem smooth_adjoint (l : ℕ) (p : Momentum) (hp : ∀ i, |p i| ≤ Real.pi) :
    atPoint (smoothRow (oddSide l))ᴴ (torusPoint p) =
      cellWaves l p * scalarLift (modeRow l p)ᴴ := by
  rw [atPoint_star,←scalarLift_star,←smooth_aliases l p hp,conjTranspose_mul,←Matrix.mul_assoc,
    waves_right,Matrix.one_mul]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.rowPhase
#print axioms XuGap.MagneticGrid.SignedCell.modeRow
#print axioms XuGap.MagneticGrid.SignedCell.point_smooth
#print axioms XuGap.MagneticGrid.SignedCell.smooth_count
#print axioms XuGap.MagneticGrid.SignedCell.phase_sum
#print axioms XuGap.MagneticGrid.SignedCell.phase_coeff
#print axioms XuGap.MagneticGrid.SignedCell.smooth_aliases
#print axioms XuGap.MagneticGrid.SignedCell.smooth_adjoint
