import SignedCellSites
import SignedCellTransport
import SignedCellSynthesis
import SignedCellStrip

/-!
# The occupied projector on the actual unitary deck block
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

open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open Matrix

variable [Fintype I] [Fintype J] {X : Matrix I J ℂ} {w : I → J → ℝ} {C : ℝ}

theorem Both.smul (h : Both w X C) (s : ℂ) : Both w (s • X) (‖s‖*C) := by
  have e (i : I) (j : J) : w i j * ‖(s • X) i j‖ = ‖s‖*(w i j * ‖X i j‖) := by
    rw [Matrix.smul_apply,norm_smul]
    ring
  constructor
  · intro i
    simp_rw [e,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.1 i) (norm_nonneg _)
  · intro j
    simp_rw [e,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 j) (norm_nonneg _)

theorem Both.weaken (h : Both w X C) {u : I → J → ℝ} (he : ∀ i j, u i j ≤ w i j) :
    Both u X C :=
  ⟨fun i => (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (he i j) (norm_nonneg _)).trans (h.1 i),
   fun j => (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (he i j) (norm_nonneg _)).trans (h.2 j)⟩

variable {n : ℕ} [NeZero n] (χ : Fin 4 → ℂ) (hχ : ∀ μ, ‖χ μ‖ = 1) (k : ℕ) (A : Config n)

def occupied (χ : Fin 4 → ℂ) (hχ : ∀ μ, ‖χ μ‖ = 1) (k : ℕ) (A : Config n) :=
  1 - positiveProjection (charSignSource χ k A) (char_hermitian χ hχ k A)

include hχ

theorem occupied_self : (occupied χ hχ k A)ᴴ = occupied χ hχ k A := by
  unfold occupied
  rw [conjTranspose_sub,conjTranspose_one,← Matrix.star_eq_conjTranspose,positiveProjection_star]

theorem occupied_idem (hd : 0 ≤ δ) (hv : loops A δ) (hs : loss δ < 1) :
    occupied χ hχ k A * occupied χ hχ k A = occupied χ hχ k A := by
  have hw := char_weighted_defect χ hχ k A δ hd hv
  have h := positiveProjection_idem _ (char_hermitian χ hχ k A) (loss δ) hs
    (fun i => (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _)
      (torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1)).trans (hw.1 i))
  unfold occupied
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h,sub_self,sub_zero]

theorem signed_error (hd : 0 ≤ δ) (hv : loops A δ) (hs : loss δ < 1) :
    Both (fullWeight n) (spectralSign _ (char_hermitian χ hχ k A) - charSignSource χ k A)
      (12 * nativeMoment 0 * (loss δ / (1-loss δ))) := by
  apply actualSignMatrix_spectral_error n k (charU χ (nativeU A)) δ hd
    (charU_norm χ hχ _ (native_norm A)) _ (charU_star χ hχ _ (native_star A)) hs
  intro x r s
  rw [char_concat_norm χ hχ]
  exact native_concat hd hv x r s

omit hχ in
def nativeCost := 12 * nativeMoment 0 * loss 1

theorem occupied_error (hd : 0 ≤ δ) (hv : loops A δ) (hs : loss δ ≤ 1/2) :
    Both (fullWeight n)
      (occupied χ hχ k A - (1/2:ℂ) • (1-charSignSource χ k A)) (nativeCost*δ) := by
  have h := (signed_error χ hχ k A hd hv (hs.trans_lt (by norm_num))).neg.smul (1/2)
  have e : occupied χ hχ k A - (1/2:ℂ) • (1-charSignSource χ k A) =
      (1/2:ℂ) • -(spectralSign _ (char_hermitian χ hχ k A) - charSignSource χ k A) := by
    unfold occupied positiveProjection
    module
  rw [e]
  apply h.mono
  have hq := loss_nonneg hd
  have hm := nativeMoment_nonneg 0
  have h1 : loss δ/(1-loss δ) ≤ 2*loss δ := by
    rw [div_le_iff₀ (by linarith : 0 < 1-loss δ)]
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hs)]
  norm_num
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
    (by positivity)).trans_eq ?_
  unfold nativeCost loss
  ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Both.smul
#print axioms XuGap.MagneticGrid.SignedCell.Both.weaken
#print axioms XuGap.MagneticGrid.SignedCell.occupied
#print axioms XuGap.MagneticGrid.SignedCell.occupied_self
#print axioms XuGap.MagneticGrid.SignedCell.occupied_idem
#print axioms XuGap.MagneticGrid.SignedCell.signed_error
#print axioms XuGap.MagneticGrid.SignedCell.nativeCost
#print axioms XuGap.MagneticGrid.SignedCell.occupied_error

/-!
# Exact reindexing of every native signed path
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

open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open Matrix
open XuGap.ActualNativeQColor (QColor QColor_summable)
open XuGap.ActualNativeBandSignConvolution (QOp)
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
open scoped InnerProductSpace

variable [NeZero L] [NeZero m]

omit [NeZero L] [NeZero m] in
def spinRead (i j : CIndex) : COp →L[ℂ] ℂ :=
  ({ toFun := fun T => colorEntry T i j
     map_add' := fun _ _ => colorEntry_add _ _ i j
     map_smul' := fun s T => by simp [colorEntry,inner_smul_right] } : COp →ₗ[ℂ] ℂ).mkContinuous
    1 fun T => (colorEntry_norm _ i j).trans_eq (one_mul _).symm

omit [NeZero m] in
theorem jump_injective (i j : Digit L) :
    Function.Injective (jump (digits L) (digits L) i j) := by
  intro r s h
  have e : (j,r) = (j,s) := (jump_bijective i).1 h
  exact congrArg Prod.snd e

theorem jump_range (x y : Site m) (i j : Digit L) (z : Index)
    (h : torusShift (m*L) (place (digits L) x i) z = place (digits L) y j) :
    z ∈ Set.range (jump (digits L) (digits L) i j) := by
  obtain ⟨⟨k,r⟩,e⟩ := (jump_bijective i).2 z
  change jump (digits L) (digits L) i k r = z at e
  rw [←e,jump_end] at h
  have hj : (torusShift m x r,k) = (y,j) := place_injective h
  have hk : k=j := congrArg Prod.snd hj
  exact ⟨r,hk ▸ e⟩

theorem jump_iff (x y : Site m) (i j : Digit L) (r : Index) :
    torusShift (m*L) (place (digits L) x i) (jump (digits L) (digits L) i j r) =
      place (digits L) y j ↔ y = torusShift m x r := by
  rw [jump_end]
  constructor
  · intro h
    have he : (torusShift m x r,j) = (y,j) := place_injective h
    exact (congrArg Prod.fst he).symm
  · intro h
    rw [h]

def samples (L k : ℕ) (r : Index) : Matrix (Digit L) (Digit L) SOp :=
  fun i j => QOp k (jump (digits L) (digits L) i j r)

variable (V : Links m L) (k : ℕ)

theorem sample_entry (x y : Node m (Digit L)) :
    HasSum (fun r => atom V (digits L) (digits L) r (samples L k r) x y)
      (charSignSource V.χ k V.A (regrid m L x) (regrid m L y)) := by
  let U := charU V.χ (nativeU V.A)
  let u := place (digits L) x.1 x.2.1
  let v := place (digits L) y.1 y.2.1
  let f := fun z : Index => if torusShift (m*L) u z = v then
    QColor k z * physicalOrderTransport (m*L) U u z else 0
  have hs : Summable f := Summable.of_norm_bounded _ (QColor_summable k)
    (transportedKernel_term_norm (torusShift (m*L)) (physicalOrderTransport (m*L) U)
      (QColor k) (physicalOrderTransport_norm _ _ (charU_norm V.χ V.unit _ (native_norm V.A))) u v)
  let d := jump (digits L) (digits L) x.2.1 y.2.1
  have he (z : Index) (hz : z ∉ Set.range d) : f z = 0 :=
    if_neg fun h => hz (jump_range _ _ _ _ _ h)
  have hh := ((jump_injective x.2.1 y.2.1).hasSum_iff he).mpr hs.hasSum
  have hm := (spinRead x.2.2 y.2.2).hasSum hh
  have heq : (fun r => atom V (digits L) (digits L) r (samples L k r) x y) =
    (fun r => spinRead x.2.2 y.2.2 (f (d r))) := by
    funext r
    simp only [atom,block,carried,f,u,v,d,jump_iff,samples,travel,U,QColor]
    split
    · rfl
    · rw [map_zero]
  rw [heq]
  exact hm

theorem sample_lift :
    lift V (digits L) (digits L) (samples L k) =
      (charSignSource V.χ k V.A).submatrix (regrid m L) (regrid m L) := by
  apply HasSum.tsum_eq
  apply Pi.hasSum.mpr
  intro x
  apply Pi.hasSum.mpr
  exact fun y => sample_entry V k x y

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.spinRead
#print axioms XuGap.MagneticGrid.SignedCell.jump_injective
#print axioms XuGap.MagneticGrid.SignedCell.jump_range
#print axioms XuGap.MagneticGrid.SignedCell.jump_iff
#print axioms XuGap.MagneticGrid.SignedCell.samples
#print axioms XuGap.MagneticGrid.SignedCell.sample_entry
#print axioms XuGap.MagneticGrid.SignedCell.sample_lift

/-!
# Folding without a factor of the number of fine sites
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
open XuGap.ActualNativeBandSignConvolution
open XuGap.ActualNativePhysicalSignDefect

variable [NeZero L]

omit [NeZero L] in
theorem reverse_jump (i j : Digit L) (r : Index) :
    jump (digits L) (digits L) i j r = -jump (digits L) (digits L) j i (-r) := by
  funext μ
  simp only [jump,Pi.neg_apply]
  ring

theorem jump_length_back (i j : Digit L) (r : Index) :
    indexLength r ≤ 4 + indexLength (jump (digits L) (digits L) i j r) := by
  have hL := width (L:=L)
  have e (μ : Fin 4) : |(r μ : ℝ)| ≤ 1 + |(jump (digits L) (digits L) i j r μ : ℝ)| := by
    let z : ℝ := (r μ:ℝ) * L + (j μ).val - (i μ).val
    have hi : ((i μ).val : ℝ) ≤ L := by exact_mod_cast (i μ).isLt.le
    have hj : ((j μ).val : ℝ) ≤ L := by exact_mod_cast (j μ).isLt.le
    have he : (jump (digits L) (digits L) i j r μ : ℝ) = z := by
      simp only [jump,digits,id_eq,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,z]
    rw [he]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hL)
    have hz := le_mul_of_one_le_right (abs_nonneg z) hL
    rw [add_mul,one_mul,show |(r μ:ℝ)| * (L:ℝ) = |(r μ:ℝ)*L| by rw [abs_mul,abs_of_nonneg (zero_le_one.trans hL)]]
    rw [abs_le]
    constructor <;> linarith [le_abs_self z,neg_le_abs z,
      Nat.cast_nonneg (α:=ℝ) (i μ).val,Nat.cast_nonneg (α:=ℝ) (j μ).val,
      show z = (r μ:ℝ)*L+(j μ).val-(i μ).val from rfl]
  refine (Finset.sum_le_sum fun μ _ => e μ).trans_eq ?_
  simp [indexLength,Finset.sum_add_distrib]

def reverseDisplacements (j : Digit L) : (Digit L × Index) ≃ Index :=
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)).trans (displacements j)).trans (Equiv.neg _)

theorem reverseDisplacements_apply (j i : Digit L) (r : Index) :
    reverseDisplacements j (i,r) = jump (digits L) (digits L) i j r :=
  (reverse_jump i j r).symm

def foldedPrice := 5*Real.exp (4*nativeRate)*nativeMoment 1

theorem folded_nonneg : 0 ≤ foldedPrice := by
  have h := nativeMoment_nonneg 1
  unfold foldedPrice
  positivity

theorem bill_jump (r z : Index) (T : SOp) (h : indexLength r ≤ 4 + indexLength z) :
    bill nativeRate r T ≤ 5*Real.exp (4*nativeRate) * bill nativeRate z T := by
  have h0 := length_nonneg z
  have he : Real.exp (nativeRate * indexLength r) ≤
      Real.exp (4*nativeRate)*Real.exp (nativeRate * indexLength z) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left h nativeRate_nonneg).trans_eq (by ring))
  have hp : 1+indexLength r ≤ 5*(1+indexLength z) := by linarith
  unfold bill
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hp he (Real.exp_pos _).le (by positivity))
    (norm_nonneg _)).trans_eq (by ring)

theorem folded_sum [Fintype I] (e : (I × Index) ≃ Index)
    (h : ∀ i r, indexLength r ≤ 4+indexLength (e (i,r))) (k : ℕ) :
    (∀ i, Summable fun r => bill nativeRate r (QOp k (e (i,r)))) ∧
    (∑ i, ∑' r, bill nativeRate r (QOp k (e (i,r)))) ≤ foldedPrice := by
  let f := fun r => bill nativeRate r (QOp k r)
  let g := fun z : I × Index => bill nativeRate z.2 (QOp k (e z))
  have hs : Summable f := by simpa only [f,bill,nativeRate,pow_one] using QOp_weighted_summable k 1
  have hb : (∑' r, f r) ≤ nativeMoment 1 := by
    simpa only [f,bill,nativeRate,nativeMoment,pow_one] using QOp_weighted_uniform k 1
  have he := (e.summable_iff.mpr hs).mul_left (5*Real.exp (4*nativeRate))
  have hg (z : I × Index) : g z ≤ 5*Real.exp (4*nativeRate)*f (e z) := bill_jump _ _ _ (h z.1 z.2)
  have hd : Summable g := Summable.of_nonneg_of_le (fun _ => bill_nonneg _ _ _) hg he
  refine ⟨fun i => hd.prod_factor i,?_⟩
  have hw := hd.tsum_le_tsum hg he
  rw [hd.tsum_prod,tsum_fintype,tsum_mul_left,e.tsum_eq f] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.reverse_jump
#print axioms XuGap.MagneticGrid.SignedCell.jump_length_back
#print axioms XuGap.MagneticGrid.SignedCell.reverseDisplacements
#print axioms XuGap.MagneticGrid.SignedCell.reverseDisplacements_apply
#print axioms XuGap.MagneticGrid.SignedCell.foldedPrice
#print axioms XuGap.MagneticGrid.SignedCell.folded_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.bill_jump
#print axioms XuGap.MagneticGrid.SignedCell.folded_sum

/-!
# The free fine cell sign and its actual occupied block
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
open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open Matrix

theorem Both.relabel [Fintype I] [Fintype J] {w : I → I → ℝ} {X : Matrix I I ℂ} {C : ℝ}
    (h : Both w X C) (e : J ≃ I) :
    Both (fun i j => w (e i) (e j)) (X.submatrix e e) C := by
  constructor
  · intro i
    exact (e.sum_comp (fun j => w (e i) j * ‖X (e i) j‖)).le.trans (h.1 (e i))
  · intro j
    exact (e.sum_comp (fun i => w i (e j) * ‖X i (e j)‖)).le.trans (h.2 (e j))

variable [NeZero L] [NeZero m] (k : ℕ)

theorem samples_row (i : Digit L) :
    (∀ j, Summable fun r => bill nativeRate r (samples L k r i j)) ∧
    (∑ j, ∑' r, bill nativeRate r (samples L k r i j)) ≤ foldedPrice :=
  folded_sum (displacements i) (jump_length_back i) k

theorem samples_col (j : Digit L) :
    (∑ i, ∑' r, bill nativeRate r (samples L k r i j)) ≤ foldedPrice := by
  have h (i : Digit L) (r : Index) :
      indexLength r ≤ 4 + indexLength (reverseDisplacements j (i,r)) := by
    rw [reverseDisplacements_apply]
    exact jump_length_back i j r
  simpa only [reverseDisplacements_apply,samples] using (folded_sum (reverseDisplacements j) h k).2

theorem samples_strip (L : ℕ) [NeZero L] :
    Strip (assemble (samples L k)) (extendKernel (samples L k)) nativeRate (4*foldedPrice) :=
  assemble_strip nativeRate_nonneg folded_nonneg
    (fun i => (samples_row k i).1) (fun i => (samples_row k i).2) (samples_col k)

theorem samples_coeff (L : ℕ) [NeZero L] : coeff (assemble (samples L k)) = samples L k :=
  assemble_coeff (fun i j => bill_summable nativeRate_nonneg ((samples_row k i).1 j))

def fineBand (L k : ℕ) : Sym (Digit L) (Digit L) :=
  (1/2:ℂ) • (1-assemble (samples L k))

def fineExtension (L k : ℕ) : Extension (Digit L) (Digit L) :=
  fun z => (1/2:ℂ) • (1-extendKernel (samples L k) z)

theorem fine_strip (L : ℕ) [NeZero L] :
    Strip (fineBand L k) (fineExtension L k) nativeRate ((1+4*foldedPrice)/2) := by
  have h := ((Strip.one nativeRate).sub (samples_strip k L)).smul (1/2)
  norm_num at h
  exact h.mono (by linarith)

variable (V : Links m L)

def fineOccupied (V : Links m L) (k : ℕ) : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ :=
  (occupied V.χ V.unit k V.A).submatrix (regrid m L) (regrid m L)

theorem fine_self : (fineOccupied V k)ᴴ = fineOccupied V k := by
  rw [fineOccupied,conjTranspose_submatrix,occupied_self]

theorem fine_idem (hd : 0 ≤ δ) (hv : loops V.A δ) (hs : loss δ < 1) :
    fineOccupied V k * fineOccupied V k = fineOccupied V k := by
  rw [fineOccupied,submatrix_mul_equiv,occupied_idem _ _ _ _ hd hv hs]

theorem fine_lift :
    lift V (digits L) (digits L) (coeff (fineBand L k)) =
    ((1/2:ℂ) • (1-charSignSource V.χ k V.A)).submatrix (regrid m L) (regrid m L) := by
  have h : HasSum (fun r => atom V (digits L) (digits L) r (samples L k r))
      ((charSignSource V.χ k V.A).submatrix (regrid m L) (regrid m L)) :=
    Pi.hasSum.mpr (fun x => Pi.hasSum.mpr fun y => sample_entry V k x y)
  change _ = (1/2:ℂ) • ((1 : Matrix (FullIndex (m*L)) (FullIndex (m*L)) ℂ).submatrix
    (regrid m L) (regrid m L) - (charSignSource V.χ k V.A).submatrix (regrid m L) (regrid m L))
  rw [submatrix_one_equiv]
  have hs := ((one_sum V (digits L)).sub h).const_smul (1/2:ℂ)
  unfold fineBand lift
  refine (tsum_congr ?_).trans hs.tsum_eq
  intro r
  rw [coeff_smul,atom_smul,coeff_sub,samples_coeff]
  exact congrArg ((1/2:ℂ) • ·) (map_sub (liftAt V (digits L) (digits L) r) _ _)

theorem fine_error (ha : a ≤ nativeRate) (hd : 0 ≤ δ) (hv : loops V.A δ)
    (hs : loss δ ≤ 1/2) :
    Both (weight m a (digits L) (digits L))
      (fineOccupied V k-lift V (digits L) (digits L) (coeff (fineBand L k))) (nativeCost*δ) := by
  rw [fineOccupied,fine_lift]
  apply ((occupied_error V.χ V.unit k V.A hd hv hs).relabel (regrid m L)).weaken
  intro i j
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha
    (dist_nonneg (digits L) (digits L) i j))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Both.relabel
#print axioms XuGap.MagneticGrid.SignedCell.samples_row
#print axioms XuGap.MagneticGrid.SignedCell.samples_col
#print axioms XuGap.MagneticGrid.SignedCell.samples_strip
#print axioms XuGap.MagneticGrid.SignedCell.samples_coeff
#print axioms XuGap.MagneticGrid.SignedCell.fineBand
#print axioms XuGap.MagneticGrid.SignedCell.fineExtension
#print axioms XuGap.MagneticGrid.SignedCell.fine_strip
#print axioms XuGap.MagneticGrid.SignedCell.fineOccupied
#print axioms XuGap.MagneticGrid.SignedCell.fine_self
#print axioms XuGap.MagneticGrid.SignedCell.fine_idem
#print axioms XuGap.MagneticGrid.SignedCell.fine_lift
#print axioms XuGap.MagneticGrid.SignedCell.fine_error
