import SignedCellPair
import SignedCellChirality
import SignedCellInverse

/-!
# The physical chiral target on all fine and coarse slots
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

def finePlus (μ : Fin 4) : Bool := decide (μ=0 ∨ μ=3)

def retained (L : ℕ) : Ambient L → Fin 4 → Bool :=
  Sum.elim (fun _ => finePlus) (fun _ μ => !(finePlus μ))

def diagKeep [DecidableEq I] (f : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal fun i => if f i then 1 else 0

def mask [DecidableEq I] (f : I → Fin 4 → Bool) : Sym I I :=
  Matrix.diagonal fun i => if f i.1 i.2 then 1 else 0

def onNodes (m : ℕ) [DecidableEq I] (f : I → Fin 4 → Bool) :
    Matrix (Node m I) (Node m I) ℂ :=
  diagKeep fun x => f x.2.1 x.2.2.2

variable [DecidableEq I]

theorem keep_mul [Fintype I] (f : I → Bool) (M : Matrix I J ℂ) (i : I) (j : J) :
    (diagKeep f * M) i j = if f i then M i j else 0 := by
  rw [diagKeep,diagonal_mul]
  split <;> simp

theorem keep_self (f : I → Bool) : (diagKeep f)ᴴ = diagKeep f := by
  ext i j
  by_cases h : i=j
  · subst j; simp [diagKeep,conjTranspose_apply]
  · simp [diagKeep,conjTranspose_apply,h,Ne.symm h]

theorem keep_idem [Fintype I] (f : I → Bool) : diagKeep f * diagKeep f = diagKeep f := by
  rw [diagKeep,diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  split <;> simp

theorem keep_norm [Fintype I] (f : I → Bool) : ‖diagKeep f‖ ≤ 1 := by
  have ht := l2_opNorm_conjTranspose_mul_self (diagKeep f)
  rw [keep_self,keep_idem] at ht
  nlinarith

theorem point_mask (f : I → Fin 4 → Bool) (x : Torus) :
    atPoint (mask f) x = diagKeep (fun i : I × Fin 4 => f i.1 i.2) := by
  ext i j
  by_cases h : i=j
  · subst j; simp [atPoint,mask,diagKeep]
    split <;> rfl
  · simp [atPoint,mask,diagKeep,h]

theorem mask_strip [Fintype I] (f : I → Fin 4 → Bool) (c : ℝ) :
    Strip (mask f) (fun _ => diagKeep (fun i : I × Fin 4 => f i.1 i.2)) c 1 := by
  refine ⟨⟨fun _ _ _ _ => differentiableAt_const _,fun _ _ => rfl,?_⟩,fun _ _ => keep_norm _⟩
  intro x i j
  exact congrArg (fun A => A i j) (point_mask f x)

theorem keep_bound [Fintype I] [Fintype J] {w : I → J → ℝ}
    {M : Matrix I J ℂ} {C : ℝ} (h : Both w M C) (hw : ∀ i j, 0 ≤ w i j)
    (f : I → Bool) : Both w (diagKeep f * M) C := by
  have he (i : I) (j : J) : w i j * ‖(diagKeep f * M) i j‖ ≤ w i j * ‖M i j‖ := by
    apply mul_le_mul_of_nonneg_left _ (hw _ _)
    rw [keep_mul]
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  exact ⟨fun i => (Finset.sum_le_sum (fun j _ => he i j)).trans (h.1 i),
    fun j => (Finset.sum_le_sum (fun i _ => he i j)).trans (h.2 j)⟩

theorem retained_fine [NeZero m] (x : Site m) (i : Digit L) (c : Fin 3) (μ : Fin 4)
    (v : Fields (m*L)) [NeZero L] :
    (if retained L (Sum.inl i) μ then nativeVector (m*L) v (place (digits L) x i,c,μ) else 0) =
    nativeVector (m*L) (plusProjection (m*L) v) (place (digits L) x i,c,μ) := by
  rw [native_plus]
  simp [retained,finePlus]

theorem retained_coarse [NeZero m] (x : Site m) (c : Fin 3) (μ : Fin 4) (v : Fields m) :
    (if retained L (Sum.inr ()) μ then nativeVector m v (x,c,μ) else 0) =
    nativeVector m (v - plusProjection m v) (x,c,μ) := by
  rw [map_sub,Pi.sub_apply,native_plus]
  by_cases h : μ=0 ∨ μ=3 <;> simp only [retained,Sum.elim_inr,finePlus,decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, h] <;> simp

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.finePlus
#print axioms XuGap.MagneticGrid.SignedCell.retained
#print axioms XuGap.MagneticGrid.SignedCell.diagKeep
#print axioms XuGap.MagneticGrid.SignedCell.mask
#print axioms XuGap.MagneticGrid.SignedCell.onNodes
#print axioms XuGap.MagneticGrid.SignedCell.keep_mul
#print axioms XuGap.MagneticGrid.SignedCell.keep_self
#print axioms XuGap.MagneticGrid.SignedCell.keep_idem
#print axioms XuGap.MagneticGrid.SignedCell.keep_norm
#print axioms XuGap.MagneticGrid.SignedCell.point_mask
#print axioms XuGap.MagneticGrid.SignedCell.mask_strip
#print axioms XuGap.MagneticGrid.SignedCell.keep_bound
#print axioms XuGap.MagneticGrid.SignedCell.retained_fine
#print axioms XuGap.MagneticGrid.SignedCell.retained_coarse

/-!
# On-site chiral compression commutes exactly with the signed lift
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

open Matrix
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open XuGap.ActualNativeHaarConvolution (coeffCLM_apply)

theorem color_spin_entry (T : SOp) (Y : ColorMat) (i j : CIndex) :
    colorEntry (spinLift T * colorLift Y) i j = Y i.1 j.1 * entryCLM i.2 j.2 T := by
  rw [colorEntry,colorBasis_inner,ContinuousLinearMap.mul_apply,spinLift_apply,colorLift_apply]
  simp only [colorBasis_apply,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true,map_smul,PiLp.smul_apply,smul_eq_mul,entryCLM_apply]

variable [Fintype I] [DecidableEq I]

theorem coeff_mask (f : I → Fin 4 → Bool) (F : Sym I J) (r : Index) (i : I) (j : J) (μ ν : Fin 4) :
    entryCLM μ ν (coeff (mask f * F) r i j) =
      if f i μ then entryCLM μ ν (coeff F r i j) else 0 := by
  rw [coeff_entry,coeff_entry,mask,Matrix.diagonal_mul]
  by_cases h : f i μ = true
  · simp only [h,if_true,one_mul]
  · rw [if_neg h,zero_mul,if_neg h,←coeffCLM_apply,map_zero]

variable [NeZero m] [NeZero L] (V : Links m L) (p : Off L I) (q : Off L J)

theorem atom_mask (f : I → Fin 4 → Bool) (F : Sym I J) (r : Index) (x : Node m I) (y : Node m J) :
    atom V p q r (coeff (mask f * F) r) x y =
      if f x.2.1 x.2.2.2 then atom V p q r (coeff F r) x y else 0 := by
  simp only [atom,block,carried,travel,physicalOrderTransport_color,color_spin_entry,coeff_mask]
  split <;> split <;> simp_all

theorem lift_mask_mul (f : I → Fin 4 → Bool) {F : Sym I J} (h : Converges V p q F) :
    lift V p q (coeff (mask f * F)) = onNodes m f * lift V p q (coeff F) := by
  apply HasSum.tsum_eq
  apply Pi.hasSum.mpr
  intro x
  apply Pi.hasSum.mpr
  intro y
  simp only [atom_mask,onNodes,keep_mul]
  by_cases hx : f x.2.1 x.2.2.2 = true
  · simp only [if_pos hx]
    exact h.entry x y
  · simp only [if_neg hx]
    exact hasSum_zero

theorem lift_mask (f : I → Fin 4 → Bool) :
    lift V p p (coeff (mask f)) = onNodes m f := by
  have he := lift_mask_mul V p p f (F:=1) (one_sum V p).summable
  rwa [Matrix.mul_one,lift_one,Matrix.mul_one] at he

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.color_spin_entry
#print axioms XuGap.MagneticGrid.SignedCell.coeff_mask
#print axioms XuGap.MagneticGrid.SignedCell.atom_mask
#print axioms XuGap.MagneticGrid.SignedCell.lift_mask_mul
#print axioms XuGap.MagneticGrid.SignedCell.lift_mask

/-!
# The rectangular row with incoming graph and both chiral output components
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
variable {D E c R : ℝ}

def chiral (m L : ℕ) := onNodes m (retained L)

def transfer (S : Matrix (Node m Unit) (Node m (Digit L)) ℂ)
    (C : Matrix (Node m (Digit L)) (Node m (Digit L)) ℂ) :=
  chiral m L * quad (1+C) Sᴴ (S*(1+C)) 1

def freeTransfer (F : Sym Unit (Digit L)) :=
  mask (retained L) * four 1 Fᴴ F 1

def freeContinuation (f : Extension Unit (Digit L)) : Extension (Ambient L) (Ambient L) :=
  fun z => diagKeep (fun i : Ambient L × Fin 4 => retained L i.1 i.2) *
    four 1 (reflected f z) (f z) 1

omit [NeZero L] in
theorem transfer_strip (h : Strip F f c D) :
    Strip (freeTransfer F) (freeContinuation f) c (2+2*D) := by
  have hx := (Strip.one (I:=Digit L) c).four h.star h (Strip.one c)
  exact ((mask_strip (retained L) c).mul hx zero_le_one).mono (by linarith)

omit [NeZero L] in
theorem target_self (m L : ℕ) : (chiral m L)ᴴ = chiral m L := keep_self _

omit [NeZero L] in
theorem target_idem (m : ℕ) [NeZero m] (L : ℕ) : chiral m L * chiral m L = chiral m L :=
  keep_idem _

omit [NeZero L] in
theorem target_range : chiral m L * transfer S C = transfer S C := by
  rw [transfer,← Matrix.mul_assoc,target_idem]

theorem transfer_lift (h : Strip F f c D) (hc : 0 < c) (hd : 0 ≤ D) (V : Links m L) :
    lift V (positions L) (positions L) (coeff (freeTransfer F)) =
    chiral m L * quad 1 (lift V (anchor L) (digits L) (coeff F))ᴴ
      (lift V (anchor L) (digits L) (coeff F)) 1 := by
  have hx := (Strip.one (I:=Digit L) c).four h.star h (Strip.one c)
  have ht := hx.converges V (positions L) (positions L) hc (by positivity)
  rw [freeTransfer,lift_mask_mul _ _ _ _ ht]
  unfold positions chiral
  rw [lift_four (one_sum V (digits L)).summable (h.star.converges V _ _ hc hd)
    (h.converges V _ _ hc hd) (one_sum V (anchor L)).summable,lift_star,lift_one,lift_one]

omit [NeZero L] in
theorem transfer_value (v : Node m (Ambient L) → ℂ) (i : Node m (Ambient L)) :
    (transfer S C *ᵥ v) i = if retained L i.2.1 i.2.2.2 then
      (quad (1+C) Sᴴ (S*(1+C)) 1 *ᵥ v) i else 0 := by
  rw [transfer,←mulVec_mulVec,chiral,onNodes,diagKeep,mulVec_diagonal]
  split <;> simp

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.chiral
#print axioms XuGap.MagneticGrid.SignedCell.transfer
#print axioms XuGap.MagneticGrid.SignedCell.freeTransfer
#print axioms XuGap.MagneticGrid.SignedCell.freeContinuation
#print axioms XuGap.MagneticGrid.SignedCell.transfer_strip
#print axioms XuGap.MagneticGrid.SignedCell.target_self
#print axioms XuGap.MagneticGrid.SignedCell.target_idem
#print axioms XuGap.MagneticGrid.SignedCell.target_range
#print axioms XuGap.MagneticGrid.SignedCell.transfer_lift
#print axioms XuGap.MagneticGrid.SignedCell.transfer_value

/-!
# Dressed rectangular transfer with an explicit weighted discrepancy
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
variable {D E c R : ℝ}

theorem graph_error {T : Matrix (Node m Unit) (Node m (Digit L)) ℂ}
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (hr : 0 ≤ R)
    (hg : Both (weight m a (digits L) (digits L)) C δ)
    (hu : Both (weight m a (anchor L) (digits L)) S R)
    (hs : Both (weight m a (anchor L) (digits L)) (S-T) E) :
    Both (weight m a (positions L) (positions L))
      (transfer S C - chiral m L * quad 1 Tᴴ T 1) (δ + E + R*δ) := by
  have hw := hs.add (hu.compose hg ha hr hd) (fun _ _ => (Real.exp_pos _).le)
  have ht := hs.star
  rw [conjTranspose_sub] at ht
  rw [transfer,← Matrix.mul_sub,quad_sub,add_sub_cancel_left,sub_self,
    Matrix.mul_add,Matrix.mul_one,add_sub_right_comm]
  refine keep_bound ?_ (fun _ _ => (Real.exp_pos _).le) _
  exact hg.quad ht hw (both_zero _ _)
    (by linarith [mul_nonneg hr hd]) (by linarith) (by linarith) (by linarith [mul_nonneg hr hd])

theorem transfer_error (h : Strip F f c D) (hc : 0 < c) (hd : 0 ≤ D)
    (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hr : 0 ≤ R)
    (hg : Both (weight m a (digits L) (digits L)) C δ)
    (hu : Both (weight m a (anchor L) (digits L)) S (R*(L:ℝ)^18))
    (hs : Both (weight m a (anchor L) (digits L))
      (S-lift V (anchor L) (digits L) (coeff F)) (E*δ*(L:ℝ)^18)) :
    Both (weight m a (positions L) (positions L))
      (transfer S C - lift V (positions L) (positions L) (coeff (freeTransfer F)))
      ((1+E+R)*δ*(L:ℝ)^18) := by
  rw [transfer_lift h hc hd]
  exact (graph_error ha hδ (by positivity) hg hu hs).mono
    (by linarith only [le_mul_of_one_le_right hδ (one_le_pow₀ (width (L:=L)) (n:=18))])

omit [NeZero m] in
theorem common_rate (hb : 0 ≤ b) (hl : b ≤ nativeRate) :
    rate L b * L ≤ nativeRate := by
  refine (le_trans ?_ hl)
  have hL := width (L:=L)
  have hc : 0 < (L:ℝ)^3 := by positivity
  rw [rate,div_mul_eq_mul_div,(div_le_iff₀ hc)]
  exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hL (by decide : 1≤3)) hb

omit [NeZero m] [NeZero L] in
theorem Strip.narrow [Fintype I] [Fintype J] [DecidableEq J] {G : Sym I J} {g : Extension I J}
    (h : Strip G g c D) (h₁ : b ≤ c) : Strip G g b D := by
  refine ⟨⟨?_,h.periodic,h.real⟩,?_⟩
  · exact fun z hz => h.regular z (fun μ => (hz μ).trans_le h₁)
  · exact fun z hz => h.cap z (fun μ => (hz μ).trans_le h₁)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.graph_error
#print axioms XuGap.MagneticGrid.SignedCell.transfer_error
#print axioms XuGap.MagneticGrid.SignedCell.common_rate
#print axioms XuGap.MagneticGrid.SignedCell.Strip.narrow

/-!
# Common curvature and analytic width for the original pair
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

variable {c D E R B ε : ℝ}

def cellCap (D : ℝ) := pairBound+2+2*D
def cellError (E R : ℝ) := coarseCost+(1+E+R)

theorem cell_one (hd : 0 ≤ D) : 1 ≤ cellCap D := by
  unfold cellCap
  linarith [pair_one]

theorem cell_nonneg (he : 0 ≤ E) (hr : 0 ≤ R) : 0 ≤ cellError E R := by
  unfold cellError
  linarith [coarse_nonneg]

def control (L : ℕ) (b c D E R B δ : ℝ) :=
  Uniform L b c (24*(L:ℝ)^4) 24 (envelope (cellCap D) 1) (cellError E R) (2*(B^2+1)) δ

theorem cell_threshold (hc : 0 < c) (hd : 0 ≤ D) (he : 0 ≤ E) (hr : 0 ≤ R) (B : ℝ) :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧ ∀ (L : ℕ) [NeZero L] (δ : ℝ),
      0 ≤ δ → δ*(L:ℝ)^56 ≤ ε → control L b c D E R B δ ∧ loss δ ≤ 1/2 := by
  have hD := zero_le_one.trans (cell_one hd)
  have h0 : 0 ≤ envelope (cellCap D) 1 := by unfold envelope; positivity
  obtain ⟨b,u,hb,hu,h⟩ := uniform_threshold hc (by norm_num : (0:ℝ) ≤ 24) h0
    (cell_nonneg he hr) (by positivity : 0 ≤ 2*(B^2+1))
  have hx := loss_nonneg (by norm_num : (0:ℝ) ≤ 1)
  refine ⟨b,min u ((1/2)/(loss 1+1)),hb,by positivity,?_⟩
  intro L _ δ hδ hs
  have hL : 1 ≤ (L:ℝ) := width
  refine ⟨h L _ δ (by linarith [one_le_pow₀ hL (n:=4)]) le_rfl hδ (hs.trans (min_le_left _ _)),?_⟩
  rw [show loss δ = loss 1*δ by unfold loss; ring]
  exact half_product hx hδ ((le_mul_of_one_le_right hδ
    (one_le_pow₀ hL (n:=56))).trans (hs.trans (min_le_right _ _)))

theorem control.rate [NeZero L] (h : control L b c D E R B δ) (hl : c ≤ nativeRate) :
    0 < rate L b ∧ rate L b * L ≤ nativeRate := by
  unfold control at h
  exact ⟨rate_pos h.positive, common_rate h.positive.le (by linarith [h.strip,h.positive])⟩

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.cellCap
#print axioms XuGap.MagneticGrid.SignedCell.cellError
#print axioms XuGap.MagneticGrid.SignedCell.cell_one
#print axioms XuGap.MagneticGrid.SignedCell.cell_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.control
#print axioms XuGap.MagneticGrid.SignedCell.cell_threshold
#print axioms XuGap.MagneticGrid.SignedCell.control.rate
