import SignedCellCoarse
import SignedCellRow
import SignedCellInverse
import SignedCellGrams

/-!
# Comparison of a fixed tree word with the averaged cover path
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

open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacter948


theorem word_difference {Y : Type*} [NormedRing Y] [NormOneClass Y] [NormedAlgebra ℂ Y]
    (n : ℕ) (U : Site n → Step → Y) (hU : ∀ x s, ‖U x s‖ ≤ 1)
    (hd : 0 ≤ δ) (hc : ∀ x s, U x s * U (torusShift n x (stepVector s)) (opposite s) = 1)
    (hl : ∀ x s t, ‖gridPath n U x [s,t,opposite s,opposite t]-1‖ ≤ δ)
    (x : Site n) (w : List Step) (r : Index) (hr : displacement stepVector w = r)
    {d : ℝ} (hw : (w.length:ℝ) ≤ d) (hR : indexLength r ≤ d) :
    ‖gridPath n U x w-orderTransport n U x r‖ ≤ 2*δ*d^2 := by
  unfold orderTransport
  rw [show gridPath n U x w - avgOrders (fun σ => gridPath n U x (orderWord r σ)) =
    avgOrders (fun σ => gridPath n U x w-gridPath n U x (orderWord r σ)) by
      rw [avgOrders_sub,avgOrders_const]]
  apply avgOrders_norm _ _ (by positivity)
  intro σ
  have h := gridPath_same_displacement n U hU δ hd hc hl x w (orderWord r σ)
    (hr.trans (orderWord_displacement _ _).symm)
  rw [orderWord_length] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (add_le_add
    (pow_le_pow_left₀ (by positivity) hw 2)
    (pow_le_pow_left₀ (length_nonneg _) hR 2)) hd).trans_eq (by ring))

variable [NeZero m] [NeZero L] (V : Links m L)

def via (x : Site (m*L)) (w : List Step) : COp :=
  phase V.χ x (displacement stepVector w) • gridPath (m*L) (nativeStep V.A) x w

theorem via_norm (x : Site (m*L)) (w : List Step) : ‖via V x w‖ ≤ 1 := by
  rw [via,phase_op_norm _ (ActualStationaryDeckCharacter948.phase_norm V.χ V.unit _ _)]
  exact gridPath_norm _ _ (native_norm V.A) _ _

theorem via_error (hd : 0 ≤ δ) (hv : loops V.A δ)
    (x : Site (m*L)) (w : List Step) (r : Index) (hr : displacement stepVector w = r)
    {d : ℝ} (hw : (w.length:ℝ) ≤ d) (hR : indexLength r ≤ d) :
    ‖via V x w - physicalOrderTransport (m*L) (charU V.χ (nativeU V.A)) x r‖ ≤ 2*δ*d^2 := by
  have hχ : ∀ μ, V.χ μ ≠ 0 := fun μ => norm_ne_zero_iff.mp (by rw [V.unit]; norm_num)
  rw [via,hr,char_physical_order V.χ hχ]
  let F := gridPath (m*L) (nativeStep V.A) x w
  let G := physicalOrderTransport (m*L) (nativeU V.A) x r
  change ‖phase V.χ x r • F - phase V.χ x r • G‖ ≤ _
  rw [show phase V.χ x r • F - phase V.χ x r • G = phase V.χ x r • (F-G)
    from (smul_sub _ _ _).symm,
    phase_op_norm _ (ActualStationaryDeckCharacter948.phase_norm V.χ V.unit _ _)]
  exact word_difference _ (nativeStep V.A) (native_norm V.A) hd (native_cancel V.A)
    hv x w r hr hw hR

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.word_difference
#print axioms XuGap.MagneticGrid.SignedCell.via
#print axioms XuGap.MagneticGrid.SignedCell.via_norm
#print axioms XuGap.MagneticGrid.SignedCell.via_error

/-!
# Radix three in the composed physical column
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

open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacter948


def tree : ℕ → Index → List Step
  | 0, _ => []
  | n+1, r =>
    (orderWord (fun μ => r μ / (3^n:ℤ)) (Equiv.refl _)).flatMap (segment (3^n)) ++
      tree n (fun μ => r μ % (3^n:ℤ))

theorem lengths_add {r s : Index} (hr : ∀ μ, 0 ≤ r μ) (hs : ∀ μ, 0 ≤ s μ) :
    indexLength (r+s) = indexLength r + indexLength s := by
  unfold indexLength
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Pi.add_apply,Int.cast_add,abs_of_nonneg (Int.cast_nonneg.mpr (hr μ) : (0:ℝ) ≤ r μ),
    abs_of_nonneg (Int.cast_nonneg.mpr (hs μ) : (0:ℝ) ≤ s μ),
    abs_of_nonneg (add_nonneg (Int.cast_nonneg.mpr (hr μ) : (0:ℝ) ≤ r μ)
      (Int.cast_nonneg.mpr (hs μ)))]

theorem tree_facts (n : ℕ) (r : Index) (hr : ∀ μ, 0 ≤ r μ ∧ r μ < (3:ℤ)^n) :
    displacement stepVector (tree n r) = r ∧ ((tree n r).length:ℝ) = indexLength r := by
  induction n generalizing r with
  | zero =>
    have hz : r=0 := by
      funext μ
      have e := hr μ
      rw [pow_zero] at e
      change r μ = 0
      omega
    rw [hz]
    simp [tree,displacement,indexLength]
  | succ n ih =>
    let s : Index := fun μ => r μ % (3^n:ℤ)
    let u : Index := fun μ => r μ / (3^n:ℤ)
    have hn : 0 < (3:ℤ)^n := by positivity
    have hs (μ) : 0 ≤ s μ ∧ s μ < (3:ℤ)^n :=
      ⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩
    have hu (μ) : 0 ≤ stretch (3^n) u μ := by
      exact mul_nonneg (Int.ediv_nonneg (hr μ).1 hn.le) (by positivity)
    have e : stretch (3^n) u + s = r := by
      funext μ
      simp only [Pi.add_apply,stretch,u,s,Nat.cast_pow,Nat.cast_ofNat]
      rw [mul_comm,add_comm,Int.emod_add_ediv]
    obtain ⟨h₁,h₂⟩ := ih s hs
    rw [tree,segment_word,displacement_append,orderWord_displacement,List.length_append,
      Nat.cast_add,orderWord_length,h₁,h₂,←lengths_add hu (fun μ => (hs μ).1),e]
    exact ⟨rfl,rfl⟩

variable [NeZero L]

def offsetWord (n : ℕ) (j : Digit L) :=
  tree n (jump (anchor L) (digits L) () j 0)

theorem tree_offset {n : ℕ} (hL : L=3^n) (j : Digit L) :
    displacement stepVector (offsetWord n j) = jump (anchor L) (digits L) () j 0 ∧
    ((offsetWord n j).length:ℝ) ≤ reach L 0 := by
  have he (μ : Fin 4) : jump (anchor L) (digits L) () j 0 μ = (j μ).val := by
    simp [jump,anchor,digits]
  have hf := tree_facts n (jump (anchor L) (digits L) () j 0) (by
    intro μ
    rw [he]
    exact ⟨by positivity,by exact_mod_cast ((j μ).isLt.trans_eq hL)⟩)
  exact ⟨hf.1,hf.2.le.trans (jump_length _ _ _ _ _)⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.tree
#print axioms XuGap.MagneticGrid.SignedCell.lengths_add
#print axioms XuGap.MagneticGrid.SignedCell.tree_facts
#print axioms XuGap.MagneticGrid.SignedCell.offsetWord
#print axioms XuGap.MagneticGrid.SignedCell.tree_offset

/-!
# The uncentered measured box in the cell Fourier basis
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

open Matrix
open scoped Matrix.L2OpNorm
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativeBandHaar (basisSpin)
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open XuGap.ActualNativeHaarConvolution (coeffCLM)


def boxBlock (L : ℕ) (w : ℂ) : Matrix (Unit × Fin 4) (Digit L × Fin 4) ℂ :=
  fun i j => if i.2=j.2 then w else 0

def box (L : ℕ) (w : ℂ) : Sym Unit (Digit L) :=
  fun i j => boxBlock L w i j • (1 : C(Torus,ℂ))

theorem box_point (L : ℕ) (w : ℂ) (x : Torus) : atPoint (box L w) x = boxBlock L w := by
  ext i j
  simp [box,atPoint]

theorem box_square (L : ℕ) (w : ℂ) :
    boxBlock L w * (boxBlock L w)ᴴ = ((L:ℂ)^4 * (w*star w)) • (1 : Matrix (Unit × Fin 4) (Unit × Fin 4) ℂ) := by
  ext ⟨⟨⟩,μ⟩ ⟨⟨⟩,ν⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h : μ=ν
  · subst ν
    simp [conjTranspose_apply,boxBlock,Matrix.one_apply,Digit,Fintype.card_fun,
      nsmul_eq_mul,ite_mul,mul_ite]
  · simp [conjTranspose_apply,boxBlock,Matrix.one_apply,Digit,Fintype.card_fun,
      nsmul_eq_mul,ite_mul,mul_ite,h,Ne.symm h]

theorem box_norm {w : ℂ} (hw : (L:ℝ)^2 * ‖w‖ ≤ 1) : ‖boxBlock L w‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self (boxBlock L w)ᴴ
  rw [conjTranspose_conjTranspose,l2_opNorm_conjTranspose,box_square] at he
  have h : ‖boxBlock L w‖*‖boxBlock L w‖ ≤ 1 := by
    rw [←he]
    refine (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unit_bound _)).trans ?_)
    rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul,norm_star]
    exact (show (L:ℝ)^4 * (‖w‖ * ‖w‖) = ((L:ℝ)^2 * ‖w‖)^2 by ring).le.trans
      (pow_le_one₀ (by positivity) hw)
  nlinarith

theorem box_strip {w : ℂ} (hw : (L:ℝ)^2 * ‖w‖ ≤ 1) (c : ℝ) :
    Strip (box L w) (fun _ => boxBlock L w) c 1 := by
  refine ⟨⟨fun _ _ _ _ => differentiableAt_const _,fun _ _ => rfl,?_⟩,fun _ _ => box_norm hw⟩
  intro x i j
  exact congrArg (fun A => A i j) (box_point L w x)

theorem box_coeff (L : ℕ) (w : ℂ) (r : Index) :
    coeff (box L w) r =
      if r=0 then (fun _ _ => w • (1:SOp) : Matrix Unit (Digit L) SOp) else 0 := by
  ext i j : 1
  apply operator_ext
  intro μ ν
  have e (r : Index) : coeffCLM r 1 = if r=0 then 1 else 0 :=
    XuGap.ActualNativeHaarMatrix.coeff_one _
  change entryCLM μ ν (spinBlock _) = _
  rw [spinBlock_entry]
  by_cases hr : r=0 <;> by_cases hm : μ=ν <;>
    simp [box,boxBlock,hr,hm,Ne.symm,e,entryCLM_apply,basisSpin,
      EuclideanSpace.single_apply,eq_comm]

variable [NeZero m] [NeZero L]

theorem box_lift (V : Links m L) (w : ℂ) :
    lift V (anchor L) (digits L) (coeff (box L w)) =
      block 0 (fun x i j => w • travel V (anchor L) (digits L) x i j 0) := by
  rw [lift,tsum_eq_single (0:Index)]
  · rw [box_coeff,if_pos rfl,atom]
    apply congrArg (block 0)
    funext x i j
    simp only [carried,spinLift_smul,spinLift_one,smul_mul_assoc,one_mul]
  · intro r hr
    rw [box_coeff,if_neg hr,atom_zero]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.boxBlock
#print axioms XuGap.MagneticGrid.SignedCell.box
#print axioms XuGap.MagneticGrid.SignedCell.box_point
#print axioms XuGap.MagneticGrid.SignedCell.box_square
#print axioms XuGap.MagneticGrid.SignedCell.box_norm
#print axioms XuGap.MagneticGrid.SignedCell.box_strip
#print axioms XuGap.MagneticGrid.SignedCell.box_coeff
#print axioms XuGap.MagneticGrid.SignedCell.box_lift

/-!
# Contact normalization across the full measured chain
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

def measuredRatio (M L : ℕ) : ℝ := ((M:ℝ)+1) / ((L:ℝ)*M+1)

def measuredWeight (M L : ℕ) : ℂ := ((Real.sqrt (measuredRatio M L) / (L:ℝ)^2 : ℝ) : ℂ)

theorem measuredRatio_pos (M L : ℕ) : 0 < measuredRatio M L := by
  unfold measuredRatio
  positivity

theorem ratio_product (M L N : ℕ) :
    measuredRatio M L * measuredRatio (L*M) N = measuredRatio M (N*L) := by
  unfold measuredRatio
  push_cast
  rw [mul_assoc (N:ℝ)]
  field_simp

theorem measuredRatio_le (M L : ℕ) [NeZero L] : measuredRatio M L ≤ 1 := by
  unfold measuredRatio
  rw [div_le_iff₀ (by positivity),one_mul]
  exact add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg M) (width (L:=L))) le_rfl

theorem chain_weight (M L N : ℕ) :
    measuredWeight M L * measuredWeight (L*M) N = measuredWeight M (N*L) := by
  unfold measuredWeight
  rw [←Complex.ofReal_mul,div_mul_div_comm,←Real.sqrt_mul (measuredRatio_pos _ _).le,
    ratio_product, Nat.cast_mul,mul_pow,mul_comm ((L:ℝ)^2)]

theorem measuredWeight_bound (M L : ℕ) [NeZero L] : (L:ℝ)^2 * ‖measuredWeight M L‖ ≤ 1 := by
  have hp : 0 < (L:ℝ)^2 := zero_lt_one.trans_le (one_le_pow₀ width)
  rw [measuredWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_div_cancel₀ _ hp.ne']
  exact Real.sqrt_le_one.mpr (measuredRatio_le M L)

theorem measuredWeight_one (M : ℕ) :
    measuredWeight M 3 = ((Real.sqrt (((M:ℝ)+1)/(3*M+1)) / 9 : ℝ) : ℂ) := by
  norm_num [measuredWeight,measuredRatio]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.measuredRatio
#print axioms XuGap.MagneticGrid.SignedCell.measuredWeight
#print axioms XuGap.MagneticGrid.SignedCell.measuredRatio_pos
#print axioms XuGap.MagneticGrid.SignedCell.ratio_product
#print axioms XuGap.MagneticGrid.SignedCell.measuredRatio_le
#print axioms XuGap.MagneticGrid.SignedCell.chain_weight
#print axioms XuGap.MagneticGrid.SignedCell.measuredWeight_bound
#print axioms XuGap.MagneticGrid.SignedCell.measuredWeight_one

/-!
# Original measured column and the two weighted bounds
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

open XuGap.ActualMagneticSignedPaths (Step stepVector opposite)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeFinitePath
open XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeOrderAverage
open XuGap.ActualNativeOrderedTransport
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacter948

open XuGap.ActualNativePhysicalSignDefect
open Matrix

variable [NeZero m] [NeZero L] {n : ℕ}
variable {w : ℂ} {V : Links m L}

def measured (V : Links m L) (n : ℕ) (w : ℂ) :=
  block 0 (fun (x : Site m) (i : Unit) (j : Digit L) =>
    w • via V (place (anchor L) x i) (offsetWord n j))

omit [NeZero m] in
theorem box_slots :
    (Fintype.card Unit:ℝ)*12 ≤ 12*(L:ℝ)^4 ∧
    (Fintype.card (Digit L):ℝ)*12 ≤ 12*(L:ℝ)^4 := by
  simp only [Digit,Fintype.card_fun,Fintype.card_fin,Fintype.card_unit,Nat.cast_one,Nat.cast_pow]
  constructor
  · linarith [one_le_pow₀ (width (L:=L)) (n:=4)]
  · exact le_of_eq (mul_comm _ _)

omit [NeZero m] [NeZero L] in
theorem box_rate (hl : a*L ≤ nativeRate) :
    12*(L:ℝ)^4 * Real.exp (a*reach L 0) ≤ linkPrice*(L:ℝ)^4 := by
  have e : Real.exp (a*reach L 0) ≤ Real.exp (4*nativeRate) := by
    apply Real.exp_le_exp.mpr
    simp only [reach, indexLength, Pi.zero_apply,Int.cast_zero,abs_zero, Finset.sum_const_zero,
      add_zero,←mul_assoc]
    linarith
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 12*(L:ℝ)^4)).trans_eq
    (by unfold linkPrice; ring)

omit [NeZero m] [NeZero L] in
theorem box_weight_le (hw : (L:ℝ)^2 * ‖w‖ ≤ 1) :
    (L:ℝ)^4 * ‖w‖ ≤ (L:ℝ)^2 := by
  exact (show (L:ℝ)^4 * ‖w‖ = (L:ℝ)^2 * ((L:ℝ)^2 * ‖w‖) by ring).le.trans
    (mul_le_of_le_one_right (by positivity) hw)

omit [NeZero m] [NeZero L] in
theorem amp (w : ℂ) (U : COp) (hu : ‖U‖ ≤ 1) : ‖w • U‖ ≤ ‖w‖ :=
  (ContinuousLinearMap.opNorm_smul_le w U).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)

omit [NeZero m] [NeZero L] in
theorem amp_error (w : ℂ) (U V : COp) {d : ℝ} (h : ‖U-V‖ ≤ d) :
    ‖w • U - w • V‖ ≤ ‖w‖ * d := by
  rw [show w • U - w • V = w • (U-V) from (smul_sub _ _ _).symm]
  exact (ContinuousLinearMap.opNorm_smul_le w (U-V)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg w))

theorem measured_bound (V : Links m L) (n : ℕ) (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hw : (L:ℝ)^2 * ‖w‖ ≤ 1) :
    Both (weight m a (anchor L) (digits L)) (measured V n w) (linkPrice*(L:ℝ)^2) := by
  unfold measured
  refine (block_bound ha box_slots.1 box_slots.2 _ _ _ _ (norm_nonneg w) ?_).mono ?_
  · intro x i j
    exact amp w _ (via_norm V _ _)
  · exact (mul_le_mul_of_nonneg_right (box_rate hl) (norm_nonneg w)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (box_weight_le hw) link_nonneg)

theorem measured_error (hL : L=3^n) (ha : 0 ≤ a) (hl : a*L ≤ nativeRate)
    (hw : (L:ℝ)^2 * ‖w‖ ≤ 1) (hd : 0 ≤ δ) (hv : loops V.A δ) :
    Both (weight m a (anchor L) (digits L))
      (measured V n w - lift V (anchor L) (digits L) (coeff (box L w)))
      (32*linkPrice*δ*(L:ℝ)^4) := by
  rw [box_lift,measured,block_sub]
  let v := 2*δ*reach L 0^2
  have hn : 0 ≤ v := by unfold v; positivity
  refine (block_bound ha box_slots.1 box_slots.2 _ _ _ _ (mul_nonneg (norm_nonneg w) hn) ?_).mono ?_
  · rintro x ⟨⟩ j
    have h := tree_offset hL j
    exact amp_error w _ _ (via_error V hd hv _ _ _ h.1 h.2 (jump_length _ _ _ _ _))
  · refine (mul_le_mul_of_nonneg_right (box_rate hl) (mul_nonneg (norm_nonneg w) hn)).trans ?_
    rw [←mul_assoc,mul_assoc linkPrice]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (box_weight_le hw) link_nonneg) hn).trans_eq ?_
    simp [v,reach,indexLength]
    ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.measured
#print axioms XuGap.MagneticGrid.SignedCell.box_slots
#print axioms XuGap.MagneticGrid.SignedCell.box_rate
#print axioms XuGap.MagneticGrid.SignedCell.box_weight_le
#print axioms XuGap.MagneticGrid.SignedCell.amp
#print axioms XuGap.MagneticGrid.SignedCell.amp_error
#print axioms XuGap.MagneticGrid.SignedCell.measured_bound
#print axioms XuGap.MagneticGrid.SignedCell.measured_error

/-!
# Discharge the column hypotheses for the physical ternary tree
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

open Matrix
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativeTorusLift (Torus)
open scoped Matrix.L2OpNorm

variable [NeZero m] [NeZero L]
variable {V : Links m L} {A : Config m}
variable {S : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
variable {C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ}
variable {F : Sym Unit (Digit L)} {f : Extension Unit (Digit L)}
variable {D E c R B : ℝ}


theorem measured_data {n : ℕ} (M k l : ℕ) (hL : L=3^n)
    (h : control L b nativeRate 1 (32*linkPrice) linkPrice B δ) (hl : loss δ ≤ 1/2)
    (hv : loops V.A δ) (hc : loops A δ) (hs : Compatible V A δ)
    (hg : Both (weight m (rate L b) (digits L) (digits L)) C δ)
    (hf : CornerFrame (freeTransfer (box L (measuredWeight M L))*pairBand L k l)
      (mask (retained L)) (pairBand L k l) (B*(L:ℝ))) :
    PairData V A k l (measured V n (measuredWeight M L)) C
      (box L (measuredWeight M L)) (fun _ => boxBlock L (measuredWeight M L))
      b nativeRate 1 (32*linkPrice) linkPrice B δ := by
  obtain ⟨ha,hr⟩ := h.rate le_rfl
  have hd := (show Uniform _ _ _ _ _ _ _ _ _ from h).curvature
  have he : 0 ≤ 32*linkPrice := mul_nonneg (by norm_num) link_nonneg
  have hw := measuredWeight_bound M L
  refine ⟨le_rfl,native_positive,zero_le_one,he,link_nonneg,hv,hc,hs,h,hl,
    box_strip hw _,hg,?_,?_,hf⟩
  · exact (measured_bound V n ha.le hr hw).mono
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ width (by decide : 2 ≤ 18)) link_nonneg)
  · exact (measured_error hL ha.le hr hw hd hv).mono
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ width (by decide : 4 ≤ 18)) (mul_nonneg he hd))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.measured_data
