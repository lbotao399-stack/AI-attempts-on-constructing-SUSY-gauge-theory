import Cutoff.Wick
import Cutoff.Exterior
import Cutoff.Charge

/-! # Crossing a final letter and pairing it with every earlier slot -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {l : Type*} [Fintype l] [DecidableEq l]
variable (f a : Grass l →ₐ[ℂ] FC n) {K : Matrix l l ℂ}
    (d : ∀ i j, antiB (f (gen i)) (f (gen j) - a (gen j)) = K i j • (1:FC n))
    (L : FC n) (q : ∀ j, L * (f (gen j) - a (gen j)) = 0)

include d in
lemma contact_move (j : l) (x : Grass l) :
    f x * (f (gen j) - a (gen j)) = f (contraction K j x) +
      (f (gen j) - a (gen j)) * f (subst (-1 : Matrix l l ℂ) x) := by
  induction x using grass_induction with
  | one => simp [contraction_sum,deriv_one]
  | add _ _ hx hy =>
    simp only [map_add,add_mul,mul_add,hx,hy]
    abel
  | smul z _ hx =>
    simp only [map_smul,smul_mul_assoc,mul_smul_comm,hx,smul_add]
  | mul x i hx =>
    have e := eq_sub_of_add_eq (d i j)
    have u : subst (-1 : Matrix l l ℂ) (gen i) = -gen i := by
      rw [subst_gen]
      simp [Matrix.one_apply,ite_smul,neg_ite]
    rw [map_mul,Matrix.mul_assoc,e,Matrix.mul_sub,mul_smul_comm,Matrix.mul_one,
      ← Matrix.mul_assoc,hx,add_mul,contraction_gen,map_sub,map_smul,map_mul,map_mul,
      u,map_mul,map_neg]
    simp only [Matrix.mul_assoc,mul_neg]
    abel

include d q

theorem contact_remove (h : Kᵀ = -K) (x : Grass l) :
    L * f (wick (K := -K) (by rw [transpose_neg,h]) x) = L * a x := by
  induction x using grass_induction with
  | one => rw [wick_one,map_one,map_one]
  | add x y hx hy => rw [map_add,map_add,Matrix.mul_add,hx,hy,map_add,Matrix.mul_add]
  | smul z x hx => rw [map_smul,map_smul,Matrix.mul_smul,hx,map_smul,Matrix.mul_smul]
  | mul x i hx =>
    let y := wick (K := -K) (by rw [transpose_neg,h]) x
    have r := congrArg (L * ·) (contact_move f a d i y)
    rw [Matrix.mul_add,← Matrix.mul_assoc L (f (gen i) - _),q,Matrix.zero_mul,
      add_zero,Matrix.mul_sub,Matrix.mul_sub] at r
    have e : contraction (-K) i y = -contraction K i y := by
      simp only [contraction_sum,Matrix.neg_apply,neg_smul,sum_neg_distrib]
    rw [wick_step,map_add,map_mul,Matrix.mul_add,e,map_neg,Matrix.mul_neg,
      sub_eq_iff_eq_add.mp r,← Matrix.mul_assoc L (f y),hx,map_mul,Matrix.mul_assoc]
    abel

theorem contact_identity (h : Kᵀ = -K) (x : Grass l) :
    L * f x = L * a (wick h x) := by
  have r := contact_remove f a d L q h (wick h x)
  rw [wick_inverse] at r
  exact r

end Paper.CutComparison
end

/-! ## Congruence of all contact coefficients under a rectangular source map -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {l : Type*} [Fintype l] [DecidableEq l]
variable (f a : Grass n →ₐ[ℂ] FC n) {K : Op n}
    (d : ∀ i j, antiB (f (gen i)) (f (gen j) - a (gen j)) = K i j • (1:FC n))
    (L : FC n) (q : ∀ j, L * (f (gen j) - a (gen j)) = 0)
    (R : Matrix l n ℂ)

lemma contact_sub (j : l) :
    f (subst R (gen j)) - a (subst R (gen j)) =
      ∑ i, R j i • (f (gen i) - a (gen i)) := by
  simp only [subst_gen,map_sum,map_smul,smul_sub,sum_sub_distrib]

include q in
lemma contact_zero (j : l) : L * (f (subst R (gen j)) - a (subst R (gen j))) = 0 := by
  rw [contact_sub,Matrix.mul_sum]
  simp only [Matrix.mul_smul,q,smul_zero,sum_const_zero]

include d in
lemma contact_pair (i j : l) :
    antiB (f (subst R (gen i))) (f (subst R (gen j)) - a (subst R (gen j))) =
      (R * K * Rᵀ) i j • (1:FC n) := by
  rw [contact_sub,antiB_sum',subst_gen,map_sum,Matrix.mul_apply,Finset.sum_smul]
  refine sum_congr rfl fun k _ => ?_
  rw [antiB_smul',antiB_sum,Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul,
    Finset.sum_smul,Finset.smul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul,antiB_smul,d,smul_smul,smul_smul,mul_comm (R j k),mul_right_comm]

include d q in
theorem contact_pullback {M : Matrix l l ℂ} (v : R * K * Rᵀ = M)
    (h : Mᵀ = -M) (x : Grass l) :
    L * f (subst R x) = L * a (subst R (wick h x)) := by
  refine contact_identity (f.comp (subst R)) (a.comp (subst R)) ?_ L
    (contact_zero f a L q R) h x
  intro i j
  rw [← v]
  exact contact_pair f a d R i j

end Paper.CutComparison
end

/-! ## The reference contraction has the article charge matrix after reindexing -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {l : Type*} [Fintype l] [DecidableEq l]

lemma dual_congruence (R : Matrix l n ℂ) (W : Matrix n l ℂ) (a : R * W = 1) (b : W * R = 1)
    (H K : Op n) (h : H * K = -1) (M : Matrix l l ℂ) (w : Wᵀ * H * W = M)
    (v : M * M = -1) : R * K * Rᵀ = M := by
  have p : M * (R * K * Rᵀ) = -1 := by
    rw [← w,Matrix.mul_assoc,← Matrix.mul_assoc W,← Matrix.mul_assoc W,b,Matrix.one_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc H,h,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_neg,
      ← transpose_mul,a,transpose_one]
  have z := congrArg (M * ·) (p.trans v.symm)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc M M M,v,Matrix.neg_mul,Matrix.neg_mul,
    Matrix.one_mul,Matrix.one_mul] at z
  exact neg_inj.mp z

lemma reference_dual {Q C : Op n} (q : IsStarProjection Q) (u : C ∈ unitary (Op n)) :
    star C * ((1-Q)-Q) * (-((1-Q)-Q) * C) = -1 := by
  have d : ((1-Q)-Q) * ((1-Q)-Q) = 1 := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      show Q * Q = Q from q.isIdempotentElem]
    abel
  rw [Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc,← Matrix.mul_assoc _ _ C,d,
    Matrix.one_mul,u.1]

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}

lemma article_contraction (k : Lattice N) (v : Site N → Lat.Vect) (h : ∀ i, ‖v i‖ = 1) :
    let R := -Complex.I • (singleBridge k)ᴴ
    R * (-((1-tickA N)-tickA N) * spotC v) * Rᵀ = onSpin chargeConj := by
  apply dual_congruence _ _ (source_left k) (source_right k) _
    _ (reference_dual reference_plane (spot_unit v h)) _ (source_charge k v)
  rw [spin_mul,charge_sq,spin_neg,spin_one]

end Paper.CutComparison
end

/-! ## Occupied and empty reference slots for the split source -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable (s : Finset n) {C : Op n} (e : cutM s * C = C * (cutM s)ᵀ)

lemma empty_left {i : n} (g : i ∉ s) : lineOp (cutM s) * put i = 0 := by
  simpa [cutM,diagonal_apply,g] using (left_put (cutM_idp s) i).symm

lemma full_left {i : n} (g : i ∈ s) : lineOp (cutM s) * takeF i = 0 := by
  simpa [cutM,diagonal_apply,g,ite_smul] using left_take (cutM_idp s) i

lemma empty_right {i : n} (g : i ∉ s) : takeF i * lineOp (cutM s) = 0 := by
  simpa [cutM,diagonal_apply,g] using (right_take (cutM_idp s) i).symm

lemma full_right {i : n} (g : i ∈ s) : put i * lineOp (cutM s) = 0 := by
  simpa [cutM,diagonal_apply,g,ite_smul] using right_put (cutM_idp s) i

include e
lemma no_cross {i j : n} (g : i ∈ s) (h : j ∉ s) : C i j = 0 ∧ C j i = 0 := by
  constructor
  · simpa [cutM,diagonal_mul,mul_diagonal,g,h] using congrFun (congrFun e i) j
  · simpa [cutM,diagonal_mul,mul_diagonal,g,h] using (congrFun (congrFun e j) i).symm

lemma empty_column {i : n} (g : i ∉ s) : lineOp (cutM s) * coupleRow C i = 0 := by
  rw [coupleRow,Matrix.mul_sum]
  refine sum_eq_zero fun j _ => ?_
  by_cases d : j ∈ s
  · rw [(no_cross s e d g).2,zero_smul,Matrix.mul_zero]
  · rw [Matrix.mul_smul,empty_left s d,smul_zero]

lemma full_column {i : n} (g : i ∈ s) : coupleRow C i * lineOp (cutM s) = 0 := by
  rw [coupleRow,Matrix.sum_mul]
  refine sum_eq_zero fun j _ => ?_
  by_cases d : j ∈ s
  · rw [Matrix.smul_mul,full_right s d,smul_zero]
  · rw [(no_cross s e g d).1,zero_smul,Matrix.zero_mul]

end Paper.CutComparison
end

/-! ## The ordered raw generator and the coefficient of its projected complement -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable (s : Finset n) {C : Op n} (g : Cᵀ = -C) (e : cutM s * C = C * (cutM s)ᵀ)

def rawAction : Grass n →ₐ[ℂ] FC n := (exteriorAction g).comp (subst (-1 : Op n))

lemma raw_gen (i : n) : rawAction g (gen i) = -(takeF i + coupleRow C i) := by
  rw [rawAction,AlgHom.comp_apply,subst_gen]
  simp [Matrix.one_apply,ite_smul,neg_ite,exterior_gen]

variable (a : Grass n →ₐ[ℂ] FC n)
    (p : ∀ i, a (gen i) = if i ∈ s then -coupleRow C i else -takeF i)
include p

lemma raw_complement (i : n) :
    rawAction g (gen i) - a (gen i) = if i ∈ s then -takeF i else -coupleRow C i := by
  rw [raw_gen,p]
  split <;> abel

include e in
lemma raw_zero (i : n) :
    lineOp (cutM s) * (rawAction g (gen i) - a (gen i)) = 0 := by
  rw [raw_complement s g a p]
  split
  · next h => rw [Matrix.mul_neg,full_left s h,neg_zero]
  · next h => rw [Matrix.mul_neg,empty_column s e h,neg_zero]

include e in
lemma raw_pair (i j : n) :
    antiB (rawAction g (gen i)) (rawAction g (gen j) - a (gen j)) =
      (-((1-cutM s)-cutM s) * C) i j • (1:FC n) := by
  have w : C j i = -C i j := congrFun (congrFun g i) j
  have d : (-((1-cutM s)-cutM s) * C) i j =
      if j ∈ s then C i j else -C i j := by
    rw [Matrix.neg_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,e]
    by_cases h : j ∈ s <;> simp [cutM,h]
  rw [d,raw_complement s g a p,raw_gen,← exterior_gen g]
  split
  · unfold antiB
    rw [neg_mul_neg,neg_mul_neg]
    change antiB _ _ = _
    rw [exterior_take,w,neg_neg]
  · unfold antiB
    rw [neg_mul_neg,neg_mul_neg]
    change antiB _ _ = _
    rw [exterior_put,w]

end Paper.CutComparison
end
