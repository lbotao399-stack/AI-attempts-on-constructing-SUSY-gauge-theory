import XuGap.BlockShuffle
import XuGap.FullMajorana

/-!
# Orientation of the physical fermion coordinates

The physical sequence is site, spin, colour, with colour varying
fastest. Decomposing spin into chirality and a two-valued label gives
a six-entry sequence per chirality. Shuffle the last two indices so
each colour gives a consecutive skew block. Its sign occurs twice
at each site, hence the shuffle preserves orientation.
-/

noncomputable section
open Matrix Equiv
open scoped ComplexConjugate Kronecker
namespace XuGap

theorem orderedPf_submatrix {P : Type*} [Fintype P] [DecidableEq P]
    (A : CBlock (Paired P)) (σ : Perm (Paired P)) :
    orderedPf (A.submatrix σ σ) = permutationWeight σ * orderedPf A := by
  rw [orderedPf, orderedPf, ← mul_div_assoc]
  congr 1
  unfold berezinTop
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft σ)
  intro τ
  change permutationWeight τ * pairingWord A (σ * τ) =
    permutationWeight σ * (permutationWeight (σ * τ) * pairingWord A (σ * τ))
  rw [permutationWeight_mul, ← mul_assoc, ← mul_assoc, permutationWeight_square, one_mul]

abbrev MajoranaPairs (n : ℕ) := (BoxSite n × Fin 2) × Fin 3

def pairOrder (n : ℕ) : Paired (MajoranaPairs n) ≃ FullSlot n where
  toFun a := ((a.1.1.2,a.2),(a.1.1.1,a.1.2))
  invFun a := (((a.2.1,a.1.1),a.2.2),a.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def spinColourPerm : Perm (Fin 3 × Fin 2) :=
  ((finProdFinEquiv (n := 2) (m := 3)).trans
    (finProdFinEquiv (n := 3) (m := 2)).symm).trans (prodComm _ _)

def spinColourShuffle (n : ℕ) : Perm (Paired (MajoranaPairs n)) :=
  (prodAssoc (BoxSite n × Fin 2) (Fin 3) (Fin 2)).symm.permCongr
    (prodCongrRight fun _ => spinColourPerm)

def physicalOrder (n : ℕ) : Paired (MajoranaPairs n) ≃ FullSlot n :=
  (spinColourShuffle n).trans (pairOrder n)

def splitSpinColour (c : Fin 3) (i : Fin 2) : Fin 2 × Fin 3 :=
  (finProdFinEquiv (m := 2) (n := 3)).symm (finProdFinEquiv (m := 3) (n := 2) (c,i))

theorem physicalOrder_apply {n : ℕ} (x : BoxSite n) (h : Fin 2) (c : Fin 3) (i : Fin 2) :
    physicalOrder n (((x,h),c),i) =
      ((h, (splitSpinColour c i).1), (x, (splitSpinColour c i).2)) := rfl

theorem physicalOrder_rank {n : ℕ} (x : BoxSite n) (h : Fin 2) (c : Fin 3) (i : Fin 2) :
    let a := physicalOrder n (((x,h),c),i)
    a.2.2.val + 3 * a.1.2.val = i.val + 2 * c.val := by
  let e := finProdFinEquiv (m := 2) (n := 3)
  have he := congrArg Fin.val (e.apply_symm_apply (finProdFinEquiv (m := 3) (n := 2) (c,i)))
  exact he

variable {n : ℕ} [NeZero n]

theorem spinColourShuffle_weight (n : ℕ) [NeZero n] :
    permutationWeight (spinColourShuffle n) = 1 := by
  unfold permutationWeight spinColourShuffle
  rw [Perm.sign_permCongr, Perm.sign_prodCongrRight, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, Int.units_mul_self]

def orientedPf (A : CBlock (FullSlot n)) : ℂ :=
  orderedPf (A.submatrix (physicalOrder n) (physicalOrder n))

theorem orientedPf_pairOrder (A : CBlock (FullSlot n)) :
    orientedPf A = orderedPf (A.submatrix (pairOrder n) (pairOrder n)) := by
  change orderedPf ((A.submatrix (pairOrder n) (pairOrder n)).submatrix
    (spinColourShuffle n) (spinColourShuffle n)) = _
  rw [orderedPf_submatrix, spinColourShuffle_weight, one_mul]

theorem orientedPf_congruence (A Y : CBlock (FullSlot n)) :
    orientedPf (Yᵀ * A * Y) = orientedPf A * Y.det := by
  let e := physicalOrder n
  unfold orientedPf
  rw [submatrix_mul _ _ _ e _ e.bijective, submatrix_mul _ _ _ e _ e.bijective,
    ← transpose_submatrix, orderedPf_congruence, det_submatrix_equiv_self]

theorem orientedPf_conj (A : CBlock (FullSlot n)) :
    conj (orientedPf A) = orientedPf (barBlock A) := by
  rw [orientedPf, orderedPf_conj]
  rfl

theorem orientedPf_continuous : Continuous (orientedPf (n := n)) :=
  orderedPf_continuous.comp (continuous_id.matrix_submatrix _ _)

end XuGap

#print axioms XuGap.orderedPf_submatrix
#print axioms XuGap.physicalOrder_apply
#print axioms XuGap.physicalOrder_rank
#print axioms XuGap.spinColourShuffle_weight
#print axioms XuGap.orientedPf_pairOrder
#print axioms XuGap.orientedPf_congruence
#print axioms XuGap.orientedPf_conj
#print axioms XuGap.orientedPf_continuous
