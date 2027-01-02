import Cutoff.Oriented
import Cutoff.Transition
import Cutoff.Flow

/-! # The sign of the invariant symmetric form in the three adjoint coordinates -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}

lemma colour_pair (v : Lat.Vect) :
    basis'ᵀ * star (fullM v) = -basis'ᴴ := by
  ext i ⟨j,k⟩
  fin_cases j
  have h : (starRingEnd ℂ) rt = rt := rt_star
  fin_cases i <;> fin_cases k <;>
    simp [basis',basis,fullM,pairM,SU.Pair.pairing,Matrix.star_apply,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_three,h,neg_div,neg_mul]

lemma spin_colour_pair (v : Lat.Vect) :
    ((1:Op SpinIdx) ⊗ₖ basis'ᵀ) * star (localPair v) =
      (spinJ ⊗ₖ (1:Op (Fin 3))) * ((1:Op SpinIdx) ⊗ₖ basis'ᴴ) := by
  have d : star (localPair v) = star spinJ ⊗ₖ star (fullM v) := by
    ext i j
    simp [localPair,Matrix.star_apply]
  rw [d,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.one_mul,colour_pair,spinJ_star]
  ext i j
  simp

end Paper.CutComparison
end

/-! ## The skew spin form on the four-seam torus -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}

lemma colour_transpose (N : ℕ+) :
    (Index.Section.spread N basis')ᵀ = Index.Section.spread N basis'ᵀ := by
  ext ⟨x,i,j⟩ ⟨y,k,l⟩
  simp only [Index.Section.spread,Matrix.transpose_apply,Matrix.of_apply,
    Matrix.kroneckerMap_apply,Matrix.one_apply]
  simp only [eq_comm]

lemma full_colour_pair (v : Site N → Lat.Vect) :
    (Index.Section.spread N basis')ᵀ * star (Cfield v) =
      onSpin spinJ * (Index.Section.spread N basis')ᴴ := by
  rw [colour_transpose,Cfield,jump_star,spread_jump,spread_star,← spin_is,Lat.spin]
  erw [jump_spread (J:=basis'ᴴ)]
  simp only [Equiv.refl_symm,Equiv.refl_apply,spin_colour_pair]
  rfl

lemma sandwich_move {n l : Type*} [Fintype n] [DecidableEq n] [Fintype l]
    (B : Matrix l n ℂ) (T S : Matrix n n ℂ) (C : Matrix l l ℂ)
    (a : Bᵀ * C = S * Bᴴ) (b : (B * T)ᴴ * (B * T) = 1)
    (c : Tᵀ = T) (d : Tᴴ = T) (q : S * T = T * S) :
    (B * T)ᵀ * C * (B * T) = S := by
  rw [conjTranspose_mul,d] at b
  rw [transpose_mul,Matrix.mul_assoc Tᵀ,a,c,← Matrix.mul_assoc T,← q,
    Matrix.mul_assoc _ T,Matrix.mul_assoc,b,Matrix.mul_one]

lemma bridge_pair (k : Lattice N) (v : Site N → Lat.Vect) :
    (bridge k)ᵀ * star (Cfield v) * bridge k = onSpin spinJ :=
  sandwich_move (Index.Section.spread N basis') (move k) (onSpin spinJ) _
    (full_colour_pair v) (bridge_left k) (move_transpose k) (move_adj k) (move_spin k spinJ)

end Paper.CutComparison
end

/-! ## Relabeling the one-particle basis on the common single-site modes -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
variable (k : Lattice N)

def singleBridge : Matrix (Single N) (Component N) ℂ :=
  (bridge k).submatrix (helix N) id

lemma single_left : (singleBridge k)ᴴ * singleBridge k = 1 := by
  rw [singleBridge,conjTranspose_submatrix,submatrix_mul_equiv,bridge_left]
  rfl

lemma single_right : singleBridge k * (singleBridge k)ᴴ = 1 := by
  rw [singleBridge,conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id,
    bridge_right]
  exact map_one (love N)

lemma single_conjugate (A : FieldOp N) :
    singleBridge k * A * (singleBridge k)ᴴ = convert k A := by
  have e : singleBridge k * A = (bridge k * A).submatrix (helix N) id :=
    (submatrix_mul _ _ _ id _ Function.bijective_id).symm
  rw [e,singleBridge,conjTranspose_submatrix,← submatrix_mul _ _ _ _ _ Function.bijective_id]
  rfl

lemma single_carry (A : FieldOp N) :
    convert k A * singleBridge k = singleBridge k * A := by
  rw [← single_conjugate,Matrix.mul_assoc,single_left,Matrix.mul_one]

lemma single_spin (v : Site N → Lat.Vect) :
    (singleBridge k)ᵀ * star (spotC v) * singleBridge k = onSpin spinJ := by
  change (singleBridge k)ᵀ * star (love N (Cfield v)) * singleBridge k = _
  rw [← map_star]
  change (singleBridge k)ᵀ * (star (Cfield v)).submatrix (helix N) (helix N) * singleBridge k = _
  rw [singleBridge,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,bridge_pair]
  rfl

end Paper.CutComparison
end

/-! ## The adjoint basis sign fixes the square of the source phase -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
variable (k : Lattice N)

lemma article_chirality :
    (1 - onSpin (N:=N) (cutM plusHalf)) - onSpin (cutM plusHalf) = -onSpin gammaFive := by
  rw [plus_matrix]
  module

lemma right_chirality {n l : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix l n ℂ) (B : Matrix n n ℂ) :
    A - A * B - A * B = A * ((1-B)-B) := by
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one]

lemma single_chirality :
    ((1-tickA N)-tickA N) * singleBridge k = singleBridge k * (-onSpin gammaFive) := by
  rw [← article_chirality,← convert_plus k,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,
    single_carry]
  exact right_chirality _ (onSpin _)

lemma article_spin : spinJ * gammaFive = chargeConj := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinJ,gammaFive,chargeConj,Matrix.mul_apply,Fin.sum_univ_four]

lemma source_charge (v : Site N → Lat.Vect) :
    (Complex.I • singleBridge k)ᵀ * (star (spotC v) * ((1-tickA N)-tickA N)) *
      (Complex.I • singleBridge k) = onSpin chargeConj := by
  rw [transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.I_mul_I,neg_one_smul,Matrix.mul_assoc,Matrix.mul_assoc,single_chirality,
    ← Matrix.mul_assoc]
  erw [← Matrix.mul_assoc,single_spin,Matrix.mul_neg,neg_neg,spin_mul,article_spin]

lemma source_left :
    (-Complex.I • (singleBridge k)ᴴ) * (Complex.I • singleBridge k) = 1 := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,single_left]

lemma source_right :
    (Complex.I • singleBridge k) * (-Complex.I • (singleBridge k)ᴴ) = 1 := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,single_right]

lemma source_carry (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) :
    overlapPair (tickA N) (spar j M (fun e => toE (U e))) * (Complex.I • singleBridge k) =
      (Complex.I • singleBridge k) * overlap k (fermionLinks U) := by
  rw [← single_identity k j M m U h,Matrix.mul_smul,single_carry,Matrix.smul_mul]

end Paper.CutComparison
end

/-! ## The ordered Majorana source on the actual occupied Wilson state -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}

lemma constant_skew (N : ℕ+) :
    (spotC (N:=N) (fun _ => basisKet (default : Aux)))ᵀ =
      -spotC (N:=N) (fun _ => basisKet (default : Aux)) :=
  starC _ (fun _ => by simp [basisKet])

/-- The exterior action of the article generators. The factor on the
one-particle map is fixed by the sign in the adjoint basis congruence.
The outer minus implements creation minus annihilation on each generator. -/
def orderedAction (k : Lattice N) : Grassmann N →ₐ[ℂ] FC (Single N) :=
  (exteriorAction (constant_skew N)).comp (subst (-(-Complex.I • (singleBridge k)ᴴ)))

theorem ordered_cone (k : Lattice N) (j : ℕ) (M : Male) (m : M.val = 1)
    (U : GaugeField (N*2)) (h : Regular (fermionLinks U)) (x : Stun N) (O : Grassmann N) :
    berezin (gaussian (onSpin chargeConj * overlap k (fermionLinks U)) * O) =
      inner ℂ (mateK N) (acts (orderedAction k O) (coneP j M (fun i => toE (U i)) x)) *
        massIntegral N := by
  let v := fun _ : Site N => basisKet (default : Aux)
  have hv : ∀ i, ‖v i‖ = 1 := fun _ => by simp [v,basisKet]
  let R := -Complex.I • (singleBridge k)ᴴ
  let W := Complex.I • singleBridge k
  have a₁ : (-R) * (-W) = 1 := by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg]; exact source_left k
  have a₂ : (-W) * (-R) = 1 := by rw [Matrix.neg_mul,Matrix.mul_neg,neg_neg]; exact source_right k
  have a₃ : (-W)ᵀ * (star (spotC v) * ((1-tickA N)-tickA N)) * (-W) =
      onSpin chargeConj := by
    rw [transpose_neg,Matrix.neg_mul,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
    exact source_charge k v
  have a₄ : overlapPair (tickA N) (spar j M (fun e => toE (U e))) * (-W) =
      (-W) * overlap k (fermionLinks U) := by
    rw [Matrix.mul_neg,Matrix.neg_mul]
    exact congrArg Neg.neg (source_carry k j M m U h)
  have a := all_sources reference_plane (occupied_plane j M m U h)
    (reference_intertwine v) (occupied_intertwine j M m U h v hv)
    (spot_unit v hv) (starC v hv) _ _ a₁ a₂ a₃
    charge_transpose a₄ (charge_overlap k _ h) O
  rw [constB v hv] at a
  exact a

end Paper.CutComparison
end
