import SignedCellCoarse
import XuGap.ActualStationaryReflectedPullSeries948

/-!
# Spectral orientation in the physical Weyl frame for every deck character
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
open XuGap.ActualNativeQColor (QColor QColor_summable)
open XuGap.ActualNativeBandSignConvolution
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
open Matrix

open XuGap.ActualFiniteSU2OverlapU01 (Slot Op chir liftSpin gradingSpin)
open XuGap.ActualStationaryReflectedPullSeries948
open XuGap.ActualNativeHalfOverlapComparator
open XuGap.ActualMagneticWeightedSign
open XuGap.ActualMagneticSignMatrix

variable {n : ℕ} [NeZero n]

theorem pull_chirality (n : ℕ) [NeZero n] : pullMatrix (gammaMatrix n) = -chir := by
  ext i j
  rcases i with ⟨x,s,c⟩
  rcases j with ⟨y,t,d⟩
  by_cases h : (x,s,c) = (y,t,d)
  · obtain ⟨rfl,rfl,rfl⟩ : x=y ∧ s=t ∧ c=d := by simpa [Prod.ext_iff] using h
    fin_cases s <;> norm_num [pullMatrix,nativeSlot,spinLabel,spinPhase,gammaMatrix,gammaSign,
      chir,liftSpin,gradingSpin,Complex.star_def,Complex.I_mul_I,
      show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 3 by decide]
  · have he : nativeSlot n (x,s,c) ≠ nativeSlot n (y,t,d) :=
      fun eq => h ((nativeSlot n).injective eq)
    rw [pullMatrix,gammaMatrix,diagonal_apply_ne _ he,mul_zero,zero_mul,Matrix.neg_apply,chir,liftSpin]
    split
    · next hh =>
      have hst : s ≠ t := fun e => h (Prod.ext hh.1 (Prod.ext e hh.2))
      fin_cases s <;> fin_cases t <;> simp_all [gradingSpin]
    · simp

theorem orientation {T : Matrix (FullIndex n) (FullIndex n) ℂ}
    (ht : T.IsHermitian) : (-pullMatrix T).IsHermitian := by
  change (-pullMatrix T)ᴴ = _
  rw [conjTranspose_neg,←pull_star,ht.eq]

theorem sign_pull {T : Matrix (FullIndex n) (FullIndex n) ℂ} {q : ℝ}
    (ht : T.IsHermitian) (hq : 0 ≤ q) (hs : q < 1)
    (h : ∀ i, ∑ j, ‖(T*T-1) i j‖ ≤ q) :
    spectralSign (-pullMatrix T) (orientation ht) = -pullMatrix (spectralSign T ht) := by
  have e : (-pullMatrix T)*(-pullMatrix T)-1 = pullMatrix (T*T-1) := by
    rw [neg_mul_neg,pull_sub',pull_mul,pull_one']
  have hr (i : Slot n) : ∑ j, ‖((-pullMatrix T)*(-pullMatrix T)-1) i j‖ ≤ q := by
    rw [e,pull_unweighted_row]
    exact h _
  unfold spectralSign
  rw [← weighted_sign_eq_spectral _ (orientation ht) q hq hs hr,
    ← weighted_sign_eq_spectral _ ht q hq hs h,e,←pull_weightedSignTail,
    pull_mul,pull_add,pull_one',neg_mul]

theorem signed_physical (χ : Fin 4 → ℂ) (hχ : ∀ μ, ‖χ μ‖ = 1)
    (k : ℕ) (A : Config n) (hd : 0 ≤ δ) (hv : loops A δ) (hs : loss δ < 1) :
    positiveProjection (-pullMatrix (charSignSource χ k A))
      (orientation (char_hermitian χ hχ k A)) = pullMatrix (occupied χ hχ k A) := by
  have hw := char_weighted_defect χ hχ k A δ hd hv
  have hr (i : FullIndex n) : ∑ j, ‖(charSignSource χ k A * charSignSource χ k A - 1) i j‖ ≤
      loss δ :=
    (Finset.sum_le_sum fun j _ => le_mul_of_one_le_left (norm_nonneg _)
      (torusWeight_ge n nativeRate nativeRate_nonneg i.1 j.1)).trans (hw.1 i)
  unfold occupied positiveProjection
  rw [sign_pull _ (loss_nonneg hd) hs hr,pull_sub',pull_smul',pull_add,pull_one']
  module

theorem signed_dirac (χ : Fin 4 → ℂ) (hχ : ∀ μ, ‖χ μ‖ = 1)
    (k : ℕ) (A : Config n) (v : Fields n) :
    nativeVector n (bandDirac (pullMatrix (occupied χ hχ k A)) v) =
      halfOverlapMatrix n (spectralSign _ (char_hermitian χ hχ k A)) *ᵥ nativeVector n v :=
  native_half _ v

theorem signed_raw (χ : Fin 4 → ℂ) (hχ : ∀ μ, ‖χ μ‖ = 1) (k : ℕ) (A : Config n) :
    -pullMatrix (charSignSource χ k A) =
      chir * ((2:ℂ) • pullMatrix (bandMatrix n k (charU χ (nativeU A))) - 1) := by
  rw [charSignSource,actualSignMatrix_band _ _ _ (charU_norm χ hχ _ (native_norm A)),pull_mul,
    pull_chirality,pull_sub',pull_smul',pull_one',neg_mul,neg_neg]

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.pull_chirality
#print axioms XuGap.MagneticGrid.SignedCell.orientation
#print axioms XuGap.MagneticGrid.SignedCell.sign_pull
#print axioms XuGap.MagneticGrid.SignedCell.signed_physical
#print axioms XuGap.MagneticGrid.SignedCell.signed_dirac
#print axioms XuGap.MagneticGrid.SignedCell.signed_raw

/-!
# Fine and coarse summands on the same ambient spin space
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

def offset (p : Off L I) (q : Off L J) : Off L (I ⊕ J) := Sum.elim p q

def splitNode (m : ℕ) (I J : Type) :
    Node m (I ⊕ J) ≃ Node m I ⊕ Node m J :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.prodSumDistrib _ _ _)

def quad (A : Matrix (Node m I) (Node m I) ℂ) (B : Matrix (Node m I) (Node m J) ℂ)
    (C : Matrix (Node m J) (Node m I) ℂ) (D : Matrix (Node m J) (Node m J) ℂ) :
    Matrix (Node m (I ⊕ J)) (Node m (I ⊕ J)) ℂ :=
  (fromBlocks A B C D).submatrix (splitNode m I J) (splitNode m I J)

def four {R : Type} (A : Matrix (I × Fin 4) (I × Fin 4) R) (B : Matrix (I × Fin 4) (J × Fin 4) R)
    (C : Matrix (J × Fin 4) (I × Fin 4) R) (D : Matrix (J × Fin 4) (J × Fin 4) R) :
    Matrix ((I ⊕ J) × Fin 4) ((I ⊕ J) × Fin 4) R :=
  (fromBlocks A B C D).submatrix (Equiv.sumProdDistrib I J _) (Equiv.sumProdDistrib I J _)

variable (A A' : Matrix (Node m I) (Node m I) ℂ) (B B' : Matrix (Node m I) (Node m J) ℂ)
    (C C' : Matrix (Node m J) (Node m I) ℂ) (D D' : Matrix (Node m J) (Node m J) ℂ)

theorem quad_sub :
    quad A B C D - quad A' B' C' D' = quad (A-A') (B-B') (C-C') (D-D') := by
  ext ⟨x,i|i,u⟩ ⟨y,j|j,v⟩ <;> rfl

theorem quad_star : (quad A B C D)ᴴ = quad Aᴴ Cᴴ Bᴴ Dᴴ := by
  rw [quad,conjTranspose_submatrix,fromBlocks_conjTranspose]
  rfl

theorem quad_mul [NeZero m] [Fintype I] [Fintype J] :
    quad A B C D * quad A' B' C' D' =
    quad (A*A'+B*C') (A*B'+B*D') (C*A'+D*C') (C*B'+D*D') := by
  unfold quad
  rw [submatrix_mul_equiv,fromBlocks_multiply]

theorem quad_one [DecidableEq I] [DecidableEq J] :
    quad (1 : Matrix (Node m I) (Node m I) ℂ) 0 0 (1 : Matrix (Node m J) (Node m J) ℂ) = 1 := by
  rw [quad,fromBlocks_one,submatrix_one_equiv]

variable {A B C D} {p : Off L I} {q : Off L J} {r s t u M : ℝ}
variable [NeZero m] [NeZero L] [Fintype I] [Fintype J]

theorem Both.quad (hA : Both (weight m a p p) A r) (hB : Both (weight m a p q) B s)
    (hC : Both (weight m a q p) C t) (hD : Both (weight m a q q) D u)
    (h₀ : r+s ≤ M) (h₁ : t+u ≤ M) (h₂ : r+t ≤ M) (h₃ : s+u ≤ M) :
    Both (weight m a (offset p q) (offset p q)) (SignedCell.quad A B C D) M := by
  have hs (f : Node m (I ⊕ J) → ℝ) :
      (∑ x, f x) = (∑ x : Node m I, f (x.1,Sum.inl x.2.1,x.2.2)) +
                     ∑ x : Node m J, f (x.1,Sum.inr x.2.1,x.2.2) := by
    rw [←(splitNode m I J).symm.sum_comp f,Fintype.sum_sum_type]
    rfl
  constructor
  · rintro ⟨x,i|i,v⟩ <;> rw [hs]
    · exact (add_le_add (hA.1 (x,i,v)) (hB.1 (x,i,v))).trans h₀
    · exact (add_le_add (hC.1 (x,i,v)) (hD.1 (x,i,v))).trans h₁
  · rintro ⟨x,i|i,v⟩ <;> rw [hs]
    · exact (add_le_add (hA.2 (x,i,v)) (hC.2 (x,i,v))).trans h₂
    · exact (add_le_add (hB.2 (x,i,v)) (hD.2 (x,i,v))).trans h₃

theorem both_zero (p : Off L I) (q : Off L J) :
    Both (weight m a p q) (0 : Matrix (Node m I) (Node m J) ℂ) 0 := by
  simp [Both]

theorem Both.diagonal (hA : Both (weight m a p p) A r) (hD : Both (weight m a q q) D u)
    (h₀ : r ≤ M) (h₁ : u ≤ M) :
    Both (weight m a (offset p q) (offset p q)) (SignedCell.quad A 0 0 D) M :=
  hA.quad (both_zero p q) (both_zero q p) hD (by simpa) (by simpa) (by simpa) (by simpa)

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.offset
#print axioms XuGap.MagneticGrid.SignedCell.splitNode
#print axioms XuGap.MagneticGrid.SignedCell.quad
#print axioms XuGap.MagneticGrid.SignedCell.four
#print axioms XuGap.MagneticGrid.SignedCell.quad_sub
#print axioms XuGap.MagneticGrid.SignedCell.quad_star
#print axioms XuGap.MagneticGrid.SignedCell.quad_mul
#print axioms XuGap.MagneticGrid.SignedCell.quad_one
#print axioms XuGap.MagneticGrid.SignedCell.Both.quad
#print axioms XuGap.MagneticGrid.SignedCell.both_zero
#print axioms XuGap.MagneticGrid.SignedCell.Both.diagonal

/-!
# Exact covariantization on the ambient direct sum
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
open XuGap.ActualNativeBandOperatorMoments (operator_ext)
open XuGap.ActualNativeHaarConvolution (coeffCLM_apply)

theorem coeff_zero (I J : Type) (r : Index) : coeff (0 : Sym I J) r = 0 := by
  ext i j : 1
  apply operator_ext
  intro μ ν
  rw [coeff_entry,Matrix.zero_apply,Matrix.zero_apply,map_zero,←coeffCLM_apply,map_zero]

variable [NeZero m] [NeZero L] (V : Links m L) (p : Off L I) (q : Off L J)

theorem lift_zero (p : Off L I) (q : Off L J) :
    lift V p q (coeff (0 : Sym I J)) = 0 := by
  simp [lift,coeff_zero,atom_zero]

def Converges (V : Links m L) (p : Off L I) (q : Off L J) (F : Sym I J) :=
  Summable (fun r => atom V p q r (coeff F r))

theorem zero_converges (p : Off L I) (q : Off L J) : Converges V p q 0 := by
  simp only [Converges,coeff_zero,atom_zero]
  exact summable_zero

variable {V p q}
variable {A : Sym I I} {B : Sym I J} {C : Sym J I} {D : Sym J J}

theorem Converges.entry {F : Sym I J} (h : Converges V p q F) (x : Node m I) (y : Node m J) :
    HasSum (fun r => atom V p q r (coeff F r) x y) (lift V p q (coeff F) x y) :=
  Pi.hasSum.mp (Pi.hasSum.mp (Summable.hasSum h) x) y

theorem quad_sum (ha : Converges V p p A) (hb : Converges V p q B)
    (hc : Converges V q p C) (hd : Converges V q q D) :
    HasSum (fun r => atom V (offset p q) (offset p q) r (coeff (four A B C D) r))
      (quad (lift V p p (coeff A)) (lift V p q (coeff B))
        (lift V q p (coeff C)) (lift V q q (coeff D))) := by
  apply Pi.hasSum.mpr
  rintro ⟨x,i|i,μ⟩ <;> apply Pi.hasSum.mpr <;> rintro ⟨y,j|j,ν⟩
  · exact ha.entry (x,i,μ) (y,j,ν)
  · exact hb.entry (x,i,μ) (y,j,ν)
  · exact hc.entry (x,i,μ) (y,j,ν)
  · exact hd.entry (x,i,μ) (y,j,ν)

theorem lift_four (ha : Converges V p p A) (hb : Converges V p q B)
    (hc : Converges V q p C) (hd : Converges V q q D) :
    lift V (offset p q) (offset p q) (coeff (four A B C D)) =
      quad (lift V p p (coeff A)) (lift V p q (coeff B))
        (lift V q p (coeff C)) (lift V q q (coeff D)) :=
  (quad_sum ha hb hc hd).tsum_eq

theorem lift_diagonal (ha : Converges V p p A) (hd : Converges V q q D) :
    lift V (offset p q) (offset p q) (coeff (four A 0 0 D)) =
      quad (lift V p p (coeff A)) 0 0 (lift V q q (coeff D)) := by
  rw [lift_four ha (zero_converges V p q) (zero_converges V q p) hd,lift_zero,lift_zero]

theorem Strip.converges [Fintype I] [Fintype J] [DecidableEq J]
    {F : Sym I J} {f : Extension I J} {c D : ℝ}
    (h : Strip F f c D) (V : Links m L) (p : Off L I) (q : Off L J)
    (hc : 0 < c) (hd : 0 ≤ D) : Converges V p q F := by
  let t := (Fintype.card I:ℝ)*12 + (Fintype.card J:ℝ)*12
  have ht : 0 ≤ t := by unfold t; positivity
  have hi : (Fintype.card I:ℝ)*12 ≤ t := le_add_of_nonneg_right (by positivity)
  have hj : (Fintype.card J:ℝ)*12 ≤ t := le_add_of_nonneg_left (by positivity)
  have hb : 0 < c/8 := by positivity
  exact (lift_bound V p q (rate_pos hb).le ht hi hj
    (h.price hb hd ht (le_mul_of_one_le_right ht (one_le_pow₀ width))
      ((div_le_self (by positivity) (one_le_pow₀ width)).trans_lt (by linarith)))).1

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.coeff_zero
#print axioms XuGap.MagneticGrid.SignedCell.lift_zero
#print axioms XuGap.MagneticGrid.SignedCell.Converges
#print axioms XuGap.MagneticGrid.SignedCell.zero_converges
#print axioms XuGap.MagneticGrid.SignedCell.Converges.entry
#print axioms XuGap.MagneticGrid.SignedCell.quad_sum
#print axioms XuGap.MagneticGrid.SignedCell.lift_four
#print axioms XuGap.MagneticGrid.SignedCell.lift_diagonal
#print axioms XuGap.MagneticGrid.SignedCell.Strip.converges

/-!
# Isometric injections of the two cell spaces and a uniform operator bound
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

def inclusion [DecidableEq J] (e : I → J) : Matrix J I ℂ :=
  fun j i => if j=e i then 1 else 0

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype I] in
theorem inclusion_star {e : I → J} (he : Function.Injective e) :
    (inclusion e)ᴴ * inclusion e = 1 := by
  ext i j
  simp [Matrix.mul_apply,inclusion,Matrix.one_apply,he.eq_iff,Finset.sum_ite_eq]
  by_cases h : i=j
  · subst j; simp
  · rw [if_neg (Ne.symm h),if_neg h]

theorem inclusion_norm {e : I → J} (he : Function.Injective e) :
    ‖inclusion e‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (inclusion e)
  rw [inclusion_star he] at h
  have h1 := l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℂ)
  rw [conjTranspose_one,Matrix.one_mul] at h1
  have h2 : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by nlinarith
  nlinarith

variable [Fintype K] [Fintype H] [DecidableEq K] [DecidableEq H]

def embed (e : I → K) (f : J → H) (X : Matrix I J ℂ) : Matrix K H ℂ :=
  inclusion e * X * (inclusion f)ᴴ

theorem embed_norm {e : I → K} {f : J → H} (he : Function.Injective e)
    (hf : Function.Injective f) (X : Matrix I J ℂ) : ‖embed e f X‖ ≤ ‖X‖ := by
  refine (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (inclusion_norm he))))
  rw [l2_opNorm_conjTranspose]
  exact inclusion_norm hf

omit [DecidableEq I] [DecidableEq J] [Fintype K] [Fintype H] in
theorem embed_formula (e : I → K) (f : J → H) (X : Matrix I J ℂ) (k : K) (l : H) :
    embed e f X k l =
      ∑ j, if l=f j then (∑ i, if k=e i then X i j else 0) else 0 := by
  simp [embed,Matrix.mul_apply,inclusion,ite_mul,mul_ite]

def leftSpin (I J : Type) (i : I × Fin 4) : (I ⊕ J) × Fin 4 := (Sum.inl i.1,i.2)
def rightSpin (I J : Type) (j : J × Fin 4) : (I ⊕ J) × Fin 4 := (Sum.inr j.1,j.2)

theorem four_bound (A : Matrix (I × Fin 4) (I × Fin 4) ℂ) (B : Matrix (I × Fin 4) (J × Fin 4) ℂ)
    (C : Matrix (J × Fin 4) (I × Fin 4) ℂ) (D : Matrix (J × Fin 4) (J × Fin 4) ℂ) :
    ‖four A B C D‖ ≤ (‖A‖+‖B‖)+(‖C‖+‖D‖) := by
  have hl : Function.Injective (leftSpin I J) := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    simp [leftSpin]
  have hr : Function.Injective (rightSpin I J) := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    simp [rightSpin]
  have h : four A B C D =
      (embed (leftSpin I J) (leftSpin I J) A + embed (leftSpin I J) (rightSpin I J) B) +
      (embed (rightSpin I J) (leftSpin I J) C + embed (rightSpin I J) (rightSpin I J) D) := by
    ext ⟨i|i,x⟩ ⟨j|j,y⟩ <;>
      simp [Matrix.add_apply,embed_formula,leftSpin,rightSpin,Fintype.sum_prod_type,
        ite_and,Finset.sum_ite_eq,four]
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (embed_norm hl hl A) (embed_norm hl hr B)))
    ((norm_add_le _ _).trans (add_le_add (embed_norm hr hl C) (embed_norm hr hr D))))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.inclusion
#print axioms XuGap.MagneticGrid.SignedCell.inclusion_star
#print axioms XuGap.MagneticGrid.SignedCell.inclusion_norm
#print axioms XuGap.MagneticGrid.SignedCell.embed
#print axioms XuGap.MagneticGrid.SignedCell.embed_norm
#print axioms XuGap.MagneticGrid.SignedCell.embed_formula
#print axioms XuGap.MagneticGrid.SignedCell.leftSpin
#print axioms XuGap.MagneticGrid.SignedCell.rightSpin
#print axioms XuGap.MagneticGrid.SignedCell.four_bound

/-!
# Analytic continuation of all four cell blocks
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
open XuGap.ActualNativeTorusLift (Torus)

theorem point_four (A : Sym I I) (B : Sym I J) (C : Sym J I) (D : Sym J J) (x : Torus) :
    atPoint (four A B C D) x = four (atPoint A x) (atPoint B x) (atPoint C x) (atPoint D x) := by
  ext ⟨i|i,μ⟩ ⟨j|j,ν⟩ <;> rfl

theorem four_star {R : Type} [Star R]
    (A : Matrix (I × Fin 4) (I × Fin 4) R) (B : Matrix (I × Fin 4) (J × Fin 4) R)
    (C : Matrix (J × Fin 4) (I × Fin 4) R) (D : Matrix (J × Fin 4) (J × Fin 4) R) :
    (four A B C D)ᴴ = four Aᴴ Cᴴ Bᴴ Dᴴ := by
  rw [four,conjTranspose_submatrix,fromBlocks_conjTranspose]
  rfl

theorem four_mul [Fintype I] [Fintype J] {R : Type} [NonUnitalNonAssocSemiring R]
    (A A' : Matrix (I × Fin 4) (I × Fin 4) R) (B B' : Matrix (I × Fin 4) (J × Fin 4) R)
    (C C' : Matrix (J × Fin 4) (I × Fin 4) R) (D D' : Matrix (J × Fin 4) (J × Fin 4) R) :
    four A B C D * four A' B' C' D' =
      four (A*A'+B*C') (A*B'+B*D') (C*A'+D*C') (C*B'+D*D') := by
  unfold four
  rw [submatrix_mul_equiv,fromBlocks_multiply]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {A : Sym I I} {B : Sym I J} {C : Sym J I} {D : Sym J J}
variable {f : Extension I I} {g : Extension I J} {h : Extension J I} {k : Extension J J}
variable {c r s t u : ℝ}

theorem Strip.zero (I J : Type) [Fintype I] [Fintype J] [DecidableEq J] (c : ℝ) :
    Strip (0 : Sym I J) (fun _ => 0) c 0 := by
  refine ⟨⟨fun _ _ _ _ => differentiableAt_const _, fun _ _ => rfl,fun _ _ _ => rfl⟩,?_⟩
  exact fun _ _ => (norm_zero).le

theorem Strip.four (ha : Strip A f c r) (hb : Strip B g c s) (hc : Strip C h c t) (hd : Strip D k c u) :
    Strip (SignedCell.four A B C D) (fun z => SignedCell.four (f z) (g z) (h z) (k z))
      c ((r+s)+(t+u)) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · rintro z hz ⟨i|i,μ⟩ ⟨j|j,ν⟩
    · exact ha.regular z hz (i,μ) (j,ν)
    · exact hb.regular z hz (i,μ) (j,ν)
    · exact hc.regular z hz (i,μ) (j,ν)
    · exact hd.regular z hz (i,μ) (j,ν)
  · intro z v
    rw [ha.periodic,hb.periodic,hc.periodic,hd.periodic]
  · rintro x ⟨i|i,μ⟩ ⟨j|j,ν⟩
    · exact ha.real x (i,μ) (j,ν)
    · exact hb.real x (i,μ) (j,ν)
    · exact hc.real x (i,μ) (j,ν)
    · exact hd.real x (i,μ) (j,ν)
  · intro z hz
    exact (four_bound _ _ _ _).trans (add_le_add (add_le_add (ha.cap z hz) (hb.cap z hz))
      (add_le_add (hc.cap z hz) (hd.cap z hz)))

theorem Strip.diagonal (ha : Strip A f c r) (hd : Strip D k c u) :
    Strip (SignedCell.four A 0 0 D) (fun z => SignedCell.four (f z) 0 0 (k z)) c (r+u) := by
  simpa only [add_zero,zero_add] using ha.four (Strip.zero I J c) (Strip.zero J I c) hd

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.point_four
#print axioms XuGap.MagneticGrid.SignedCell.four_star
#print axioms XuGap.MagneticGrid.SignedCell.four_mul
#print axioms XuGap.MagneticGrid.SignedCell.Strip.zero
#print axioms XuGap.MagneticGrid.SignedCell.Strip.four
#print axioms XuGap.MagneticGrid.SignedCell.Strip.diagonal

/-!
# The actual signed fine occupied and coarse empty pair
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

open XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualNativeSpectralProjection
open XuGap.ActualStationaryDeckCharacterPath948
open XuGap.ActualStationaryDeckCharacterDefect948
open XuGap.ActualNativeQColor (QColor QColor_summable)
open XuGap.ActualNativeBandSignConvolution
open XuGap.ActualMagneticTransportedConvolution (transportedKernel transportedKernel_term_norm)
open Matrix

open scoped Matrix.L2OpNorm

abbrev Ambient (L : ℕ) := Digit L ⊕ Unit

def positions (L : ℕ) [NeZero L] : Off L (Ambient L) := offset (digits L) (anchor L)

theorem ambient_slots [NeZero L] : (Fintype.card (Ambient L) : ℝ)*12 ≤ 24*(L:ℝ)^4 := by
  simp only [Ambient,Digit,Fintype.card_sum,Fintype.card_unit,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  linarith [one_le_pow₀ (width (L:=L)) (n:=4)]

theorem native_positive : 0 < nativeRate := by
  unfold nativeRate
  exact div_pos ActualNativeGlobalBand.globalWidth_pos (by norm_num)

def pairBand (L k l : ℕ) : Sym (Ambient L) (Ambient L) :=
  four (fineBand L k) 0 0 (coarseBand l)

def pairExtension (L k l : ℕ) : Extension (Ambient L) (Ambient L) :=
  fun z => four (fineExtension L k z) 0 0 (coarseExtension l z)

def pairBound := (1+4*foldedPrice)/2 + (1+4*nativeMoment 1)/2

theorem pair_one : 1 ≤ pairBound := by
  unfold pairBound
  linarith [folded_nonneg,nativeMoment_nonneg 1]

variable [NeZero m] [NeZero L] (V : Links m L) (A : Config m) (k l : ℕ)

theorem pair_strip (L : ℕ) [NeZero L] :
    Strip (pairBand L k l) (pairExtension L k l) nativeRate pairBound :=
  (fine_strip k L).diagonal (coarse_strip l)

def pairProjection (V : Links m L) (A : Config m) (k l : ℕ) :
    Matrix (Node m (Ambient L)) (Node m (Ambient L)) ℂ :=
  quad (fineOccupied V k) 0 0 (coarseEmpty V A l)

theorem pair_self : (pairProjection V A k l)ᴴ = pairProjection V A k l := by
  rw [pairProjection,quad_star,fine_self,coarse_self,conjTranspose_zero,conjTranspose_zero]

theorem pair_idem (hd : 0 ≤ δ) (hv : loops V.A δ) (hc : loops A δ) (hs : loss δ < 1) :
    pairProjection V A k l * pairProjection V A k l = pairProjection V A k l := by
  rw [pairProjection,quad_mul,fine_idem _ _ hd hv hs,coarse_idem _ _ _ hd hc hs]
  simp only [Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]

theorem pair_lift :
    lift V (positions L) (positions L) (coeff (pairBand L k l)) =
      quad (lift V (digits L) (digits L) (coeff (fineBand L k))) 0 0
        (lift V (anchor L) (anchor L) (coeff (coarseBand l))) := by
  have hf := folded_nonneg
  have hc := nativeMoment_nonneg 1
  exact lift_diagonal ((fine_strip k L).converges V _ _ native_positive (by positivity))
    ((coarse_strip l).converges V _ _ native_positive (by positivity))

theorem pair_error (ha : 0 ≤ a) (hl : a*L ≤ nativeRate) (hd : 0 ≤ δ)
    (hv : loops V.A δ) (h : Compatible V A δ) (hc : loops A δ) (hs : loss δ ≤ 1/2) :
    Both (weight m a (positions L) (positions L))
      (pairProjection V A k l - lift V (positions L) (positions L) (coeff (pairBand L k l)))
      (coarseCost*δ) := by
  have hm : a ≤ nativeRate := (le_mul_of_one_le_right ha width).trans hl
  rw [pair_lift,pairProjection,quad_sub,sub_zero,sub_zero]
  have he : nativeCost ≤ coarseCost := le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) link_nonneg) (nativeMoment_nonneg _))
  exact (fine_error k V hm hd hv hs).diagonal (coarse_error V A l ha hl hd h hc hs)
    (mul_le_mul_of_nonneg_right he hd) le_rfl

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.Ambient
#print axioms XuGap.MagneticGrid.SignedCell.positions
#print axioms XuGap.MagneticGrid.SignedCell.ambient_slots
#print axioms XuGap.MagneticGrid.SignedCell.native_positive
#print axioms XuGap.MagneticGrid.SignedCell.pairBand
#print axioms XuGap.MagneticGrid.SignedCell.pairExtension
#print axioms XuGap.MagneticGrid.SignedCell.pairBound
#print axioms XuGap.MagneticGrid.SignedCell.pair_one
#print axioms XuGap.MagneticGrid.SignedCell.pair_strip
#print axioms XuGap.MagneticGrid.SignedCell.pairProjection
#print axioms XuGap.MagneticGrid.SignedCell.pair_self
#print axioms XuGap.MagneticGrid.SignedCell.pair_idem
#print axioms XuGap.MagneticGrid.SignedCell.pair_lift
#print axioms XuGap.MagneticGrid.SignedCell.pair_error
