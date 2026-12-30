import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Original U08 actual padded Weyl reset (15:33:22, 16:44:48).
   The complementary Weyl block is scaled by the same positive norm,
   not by the identity. This file proves the literal finite reset
   algebra and whole-coordinate squared norm, not analytic Return. -/
namespace OriginalActualVariableReset
open scoped BigOperators

abbrev Pair := ℂ × ℂ
abbrev Ambient := Pair × Pair

def pairSize (v : Pair) : ℝ := Complex.normSq v.1 + Complex.normSq v.2
def paired (a b : ℂ) (v : Pair) : Pair :=
  (a*v.1 - (starRingEnd ℂ) b*v.2, b*v.1 + (starRingEnd ℂ) a*v.2)
def scalarPair (c : ℂ) (v : Pair) : Pair := (c*v.1, c*v.2)
def rhoSq (a b : ℂ) : ℝ := Complex.normSq a + Complex.normSq b

theorem paired_norm (a b : ℂ) (v : Pair) :
    pairSize (paired a b v) = rhoSq a b * pairSize v := by
  rcases v with ⟨x,y⟩
  simp only [paired, pairSize, rhoSq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem scalar_norm (c : ℂ) (v : Pair) :
    pairSize (scalarPair c v) = Complex.normSq c * pairSize v := by
  simp only [scalarPair, pairSize, Complex.normSq_mul]
  ring

def adjointPaired (a b : ℂ) (v : Pair) := paired ((starRingEnd ℂ) a) (-b) v

theorem adjoint_paired (a b : ℂ) (v : Pair) :
    adjointPaired a b (paired a b v) = scalarPair (rhoSq a b : ℂ) v := by
  rcases v with ⟨x,y⟩
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [adjointPaired, paired, scalarPair, rhoSq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

def ambientSize (v : Ambient) : ℝ := pairSize v.1 + pairSize v.2
def actualReset (a b : ℂ) (r : ℝ) (v : Ambient) : Ambient :=
  (paired a b v.1, scalarPair (r : ℂ) v.2)
noncomputable def actualInverseReset (a b : ℂ) (r : ℝ) (v : Ambient) : Ambient :=
  (scalarPair ((r*r)⁻¹ : ℝ) (adjointPaired a b v.1), scalarPair (r⁻¹ : ℝ) v.2)

theorem ambient_reset_norm (a b : ℂ) (r : ℝ) (v : Ambient)
    (hr : rhoSq a b = r*r) : ambientSize (actualReset a b r v) = (r*r)*ambientSize v := by
  simp only [ambientSize, actualReset, paired_norm, scalar_norm, Complex.normSq_ofReal, hr]
  ring

theorem ambient_inverse_reset_norm (a b : ℂ) (r : ℝ) (v : Ambient)
    (hr : rhoSq a b = r*r) (hp : r ≠ 0) :
    ambientSize (actualInverseReset a b r v) = (r*r)⁻¹ * ambientSize v := by
  simp only [ambientSize, actualInverseReset, scalar_norm, adjointPaired, paired_norm,
    Complex.normSq_ofReal, rhoSq, Complex.normSq_conj, Complex.normSq_neg] at *
  rw [hr]
  field_simp

theorem inverse_reset_left (a b : ℂ) (r : ℝ) (v : Ambient)
    (hr : rhoSq a b = r*r) (hp : r ≠ 0) :
    actualInverseReset a b r (actualReset a b r v) = v := by
  simp only [actualInverseReset, actualReset, adjoint_paired, hr, scalarPair]
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hp
  have hcc : (r*r : ℝ) ≠ 0 := mul_ne_zero hp hp
  apply Prod.ext <;> apply Prod.ext <;>
    push_cast <;> field_simp

def countSize {I : Type*} [Fintype I] (v : I → Ambient) : ℝ :=
  ∑ i, ambientSize (v i)

theorem count_reset_norm {I : Type*} [Fintype I] (a b : ℂ) (r : ℝ)
    (v : I → Ambient) (hr : rhoSq a b = r*r) :
    countSize (fun i => actualReset a b r (v i)) = r*r*countSize v := by
  simp only [countSize, ambient_reset_norm a b r _ hr, Finset.mul_sum]

theorem count_inverse_reset_norm {I : Type*} [Fintype I] (a b : ℂ) (r : ℝ)
    (v : I → Ambient) (hr : rhoSq a b = r*r) (hp : r ≠ 0) :
    countSize (fun i => actualInverseReset a b r (v i)) = (r*r)⁻¹*countSize v := by
  simp only [countSize, ambient_inverse_reset_norm a b r _ hr hp, Finset.mul_sum]

end OriginalActualVariableReset


/- Literal projected metric adjoint transfer of Original U08:
   G = L^-1 Eᴴ W_f E ; Tᴴ = L^-1 C_f E G^-1/2.
   C_f and inverse square root are the actual same band stationary
   positive metric factors (their analytic construction is separate). -/
namespace OriginalActualProjectedGram
open scoped Matrix BigOperators

variable {F C : Type*} [Fintype F] [Fintype C]

def fineGram (k : ℂ) (E : Matrix F C ℂ) (W : Matrix F F ℂ) : Matrix C C ℂ :=
  k • (Eᴴ * W * E)

def measuredAdj (k : ℂ) (E : Matrix F C ℂ) (A : Matrix F F ℂ) (B : Matrix C C ℂ) :
    Matrix F C ℂ := k • (A * E * B)

theorem actual_projected_gram (k : ℝ) (E : Matrix F C ℂ) (A W : Matrix F F ℂ)
    (B P : Matrix C C ℂ) (ha : Aᴴ = A) (hw : A*A = W)
    (hb : Bᴴ = B) (hg : B * fineGram (k : ℂ) E W * B = P) :
    (measuredAdj (k : ℂ) E A B)ᴴ * measuredAdj (k : ℂ) E A B = (k : ℂ) • P := by
  unfold measuredAdj fineGram at *
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ha, hb]
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hprod : B * (Eᴴ * A) * (A * E * B) = B * (Eᴴ * W * E) * B := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A A (E*B), hw]
  rw [hprod]
  rw [← hg]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

def countSq {I : Type*} [Fintype I] (v : I → ℂ) : ℝ :=
  ∑ i, Complex.normSq (v i)
def quad {I : Type*} [Fintype I] (Q : Matrix I I ℂ) (v : I → ℂ) : ℝ :=
  (dotProduct (star v) (Q.mulVec v)).re

theorem count_dot {I : Type*} [Fintype I] (v : I → ℂ) :
    (dotProduct (star v) v).re = countSq v := by
  unfold dotProduct countSq
  change Complex.reAddGroupHom (∑ i, star v i * v i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (star (v i) * v i).re = Complex.normSq (v i)
  simp [Complex.normSq_apply, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]

theorem gram_read (M : Matrix F C ℂ) (v : C → ℂ) :
    countSq (M.mulVec v) = quad (Mᴴ*M) v := by
  rw [← count_dot, Matrix.star_mulVec, quad, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]

theorem count_nonneg {I : Type*} [Fintype I] (v : I → ℂ) :
    0 ≤ countSq v := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

theorem quad_add {I : Type*} [Fintype I] (A B : Matrix I I ℂ) (v : I → ℂ) :
    quad (A+B) v = quad A v + quad B v := by
  unfold quad dotProduct
  simp [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem quad_real_smul {I : Type*} [Fintype I] (k : ℝ) (A : Matrix I I ℂ) (v : I → ℂ) :
    quad ((k : ℂ) • A) v = k*quad A v := by
  unfold quad dotProduct
  simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  have h (i : I) : star (v i) * (k : ℂ) * A.mulVec v i =
      (k : ℂ) * (star (v i) * A.mulVec v i) := by ring
  change (∑ i, star (v i) * (k : ℂ) * A.mulVec v i).re = _
  simp only [h, ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem projector_read_le [DecidableEq C] (P : Matrix C C ℂ) (v : C → ℂ)
    (hp : Pᴴ = P) (hi : P*P=P) : quad P v ≤ countSq v := by
  have hcp : (1-P)ᴴ = 1-P := by simp [hp]
  have hci : (1-P)*(1-P)=1-P := by simp [Matrix.sub_mul, Matrix.mul_sub, hi]
  have hnon : 0 ≤ quad (1-P) v := by
    have h := count_nonneg ((1-P).mulVec v)
    rw [gram_read, hcp, hci] at h
    exact h
  have hs : quad P v + quad (1-P) v = countSq v := by
    rw [← quad_add]
    have h : P+(1-P)=1 := by rw [add_comm P, sub_add_cancel]
    rw [h]
    unfold quad
    rw [Matrix.one_mulVec, count_dot]
  linarith

theorem actual_measured_norm [DecidableEq C] (k : ℝ) (E : Matrix F C ℂ)
    (A W : Matrix F F ℂ) (B P : Matrix C C ℂ) (v : C → ℂ)
    (hk : 0 ≤ k) (ha : Aᴴ=A) (hw : A*A=W) (hb : Bᴴ=B)
    (hg : B*fineGram (k : ℂ) E W*B=P) (hp : Pᴴ=P) (hi : P*P=P) :
    countSq ((measuredAdj (k : ℂ) E A B).mulVec v) ≤ k*countSq v := by
  rw [gram_read, actual_projected_gram k E A W B P ha hw hb hg, quad_real_smul]
  exact mul_le_mul_of_nonneg_left (projector_read_le P v hp hi) hk

end OriginalActualProjectedGram

/- Native original U01 Site×Fin4×Fin3 binding of the padded reset.
   The first Weyl block is tested here; second is symmetric via the
   actual ordering swap. All ambient coordinates, including spectator
   color and site, receive the same scalar norm. -/
namespace OriginalActualVariableNativeSlot
open scoped Matrix BigOperators
open OriginalActualVariableReset
abbrev Slot := XuGap.ActualFiniteSU2OverlapU01.Slot
abbrev Site := XuGap.ActualFiniteSU2OverlapU01.Site

def splitNative {n : ℕ} (v : Slot n → ℂ) (i : Site n × Fin 3) : Ambient :=
  ((v (i.1,0,i.2),v (i.1,1,i.2)),(v (i.1,2,i.2),v (i.1,3,i.2)))

def joinNative {n : ℕ} (v : Site n × Fin 3 → Ambient) (i : Slot n) : ℂ :=
  ![(v (i.1,i.2.2)).1.1,(v (i.1,i.2.2)).1.2,
    (v (i.1,i.2.2)).2.1,(v (i.1,i.2.2)).2.2] i.2.1

theorem split_join {n : ℕ} (v : Site n × Fin 3 → Ambient) :
    splitNative (joinNative v) = v := by
  funext i
  rcases i with ⟨s,c⟩
  simp [splitNative, joinNative]

theorem join_split {n : ℕ} (v : Slot n → ℂ) :
    joinNative (splitNative v) = v := by
  funext i
  rcases i with ⟨s,k,c⟩
  fin_cases k <;> simp [splitNative, joinNative]

theorem actual_slot_norm {n : ℕ} (v : Site n × Fin 3 → Ambient) :
    OriginalActualProjectedGram.countSq (joinNative v) = countSize v := by
  unfold OriginalActualProjectedGram.countSq countSize
  rw [Fintype.sum_prod_type (fun i : Slot n => Complex.normSq (joinNative v i)),
    Fintype.sum_prod_type (fun i : Site n × Fin 3 => ambientSize (v i))]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Fintype.sum_prod_type (fun p : Fin 4 × Fin 3 => Complex.normSq (joinNative v (s,p))), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  simp [joinNative, Fin.sum_univ_succ, ambientSize, pairSize, add_assoc]

def swapWeyl (v : Ambient) : Ambient := (v.2,v.1)
theorem swap_norm (v : Ambient) : ambientSize (swapWeyl v) = ambientSize v := by
  simp only [ambientSize, swapWeyl]
  exact add_comm _ _
noncomputable def chiralityInverse (chirality : Bool) (a b : ℂ) (r : ℝ)
    (v : Ambient) : Ambient :=
  if chirality then actualInverseReset a b r v
  else swapWeyl (actualInverseReset a b r (swapWeyl v))

theorem chirality_inverse_norm (chirality : Bool) (a b : ℂ) (r : ℝ) (v : Ambient)
    (hr : rhoSq a b=r*r) (hp : r≠0) :
    ambientSize (chiralityInverse chirality a b r v) = (r*r)⁻¹ * ambientSize v := by
  cases chirality <;> simp [chiralityInverse, ambient_inverse_reset_norm a b r _ hr hp, swap_norm]

noncomputable def nativeInverseReset {n : ℕ} (chirality : Bool) (a b : ℂ) (r : ℝ)
    (v : Slot n → ℂ) : Slot n → ℂ :=
  joinNative (fun i => chiralityInverse chirality a b r (splitNative v i))

theorem actual_native_inverse_norm {n : ℕ} (chirality : Bool) (a b : ℂ) (r : ℝ)
    (v : Slot n → ℂ) (hr : rhoSq a b=r*r) (hp : r≠0) :
    OriginalActualProjectedGram.countSq (nativeInverseReset chirality a b r v) =
      (r*r)⁻¹ * OriginalActualProjectedGram.countSq v := by
  unfold nativeInverseReset
  rw [actual_slot_norm]
  simp only [countSize, chirality_inverse_norm chirality a b r _ hr hp, ← Finset.mul_sum]
  change (r*r)⁻¹ * countSize (splitNative v) = _
  rw [← actual_slot_norm, join_split]

def blockJ : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;-1,0]

theorem actual_paired_block_form (D : Matrix (Fin 2) (Fin 2) ℂ)
    (h : D * blockJ = blockJ * D.map (starRingEnd ℂ)) :
    D = !![D 0 0,-(starRingEnd ℂ) (D 1 0);D 1 0,(starRingEnd ℂ) (D 0 0)] := by
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) h
  have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 0) h
  simp [blockJ, Matrix.mul_apply, Fin.sum_univ_succ] at h01 h11
  have h01' : D 0 1 = -(starRingEnd ℂ) (D 1 0) := by
    simpa only [neg_neg] using congrArg (fun x : ℂ => -x) h01
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

def nativeSpinReset (a b : ℂ) (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a,-(starRingEnd ℂ) b,0,0;
     b,(starRingEnd ℂ) a,0,0;
     0,0,r,0;
     0,0,0,r]

theorem actual_native_spin_reality (a b : ℂ) (r : ℝ) :
    nativeSpinReset a b r * XuGap.ActualFiniteSU2OverlapU01.spinJ =
    XuGap.ActualFiniteSU2OverlapU01.spinJ * (nativeSpinReset a b r).map (starRingEnd ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeSpinReset, XuGap.ActualFiniteSU2OverlapU01.spinJ, Matrix.mul_apply,
      Fin.sum_univ_succ]

theorem count_wave {n : ℕ} (z : ℝ) (v : Slot n → ℂ) :
    OriginalActualProjectedGram.countSq (fun i => (Real.exp (z/2) : ℂ) * v i) =
      Real.exp z * OriginalActualProjectedGram.countSq v := by
  unfold OriginalActualProjectedGram.countSq
  simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
  rw [← Real.exp_add]
  ring_nf

/-- Row carrier V=D^-1 e^{z/2} T acts on a row. We represent
its conjugate column, so the reset here is (D^-1)ᴴ, not D^-1. -/
noncomputable def nativeAdjointInverseReset {n : ℕ} (chirality : Bool)
    (a b : ℂ) (r : ℝ) (v : Slot n → ℂ) : Slot n → ℂ :=
  nativeInverseReset chirality ((starRingEnd ℂ) a) (-b) r v

theorem native_adjoint_inverse_norm {n : ℕ} (chirality : Bool)
    (a b : ℂ) (r : ℝ) (v : Slot n → ℂ) (hr : rhoSq a b=r*r) (hp : r≠0) :
    OriginalActualProjectedGram.countSq (nativeAdjointInverseReset chirality a b r v) =
      (r*r)⁻¹*OriginalActualProjectedGram.countSq v := by
  unfold nativeAdjointInverseReset
  apply actual_native_inverse_norm chirality _ _ r v _ hp
  simpa [rhoSq, Complex.normSq_conj, Complex.normSq_neg] using hr

noncomputable def actualStep {n m : ℕ} (T : Matrix (Slot m) (Slot n) ℂ) (chirality : Bool) (a b : ℂ)
    (r z : ℝ) (v : Slot n → ℂ) : Slot m → ℂ :=
  T.mulVec (fun i => (Real.exp (z/2) : ℂ) * nativeAdjointInverseReset chirality a b r v i)

theorem actual_native_variable_step {n m : ℕ}
    (E : Matrix (Slot m) (Slot n) ℂ)
    (A W : Matrix (Slot m) (Slot m) ℂ) (B P : Matrix (Slot n) (Slot n) ℂ)
    (k r z : ℝ) (chirality : Bool) (a b : ℂ) (v : Slot n → ℂ)
    (hk : 0≤k) (hr : rhoSq a b=r*r) (hpr : r≠0)
    (ha : Aᴴ=A) (hw : A*A=W) (hb : Bᴴ=B)
    (hg : B*OriginalActualProjectedGram.fineGram (k : ℂ) E W*B=P)
    (hp : Pᴴ=P) (hi : P*P=P) :
    OriginalActualProjectedGram.countSq
      (actualStep (OriginalActualProjectedGram.measuredAdj (k : ℂ) E A B) chirality a b r z v)
    ≤ k * ((r*r)⁻¹ * Real.exp z) * OriginalActualProjectedGram.countSq v := by
  unfold actualStep
  apply le_trans (OriginalActualProjectedGram.actual_measured_norm k E A W B P _ hk ha hw hb hg hp hi)
  rw [count_wave, native_adjoint_inverse_norm chirality a b r v hr hpr]
  exact le_of_eq (by ring)

end OriginalActualVariableNativeSlot


/- Actual physical variable norm scaling for the original U08
   projected measured carrier. The local weight is the exponential
   of the signed analytic scalar remainder from the same fitted
   Tangent/Return. No uniform ratio or arbitrary prefix replacement. -/
namespace OriginalActualVariableProductMul
open scoped BigOperators

theorem adjacent_product (a a' b b' w y y' : ℝ)
    (ha : 0<a) (ha' : 0<a') (hb : 0<b) (hb' : 0<b')
    (h : y' ≤ (a'/a)*(b/b')*w*y) :
    b'/a'*y' ≤ w*(b/a*y) := by
  calc
    b'/a'*y' ≤ (b'/a')*((a'/a)*(b/b')*w*y) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hb'.le ha'.le)
    _ = w*(b/a*y) := by field_simp

theorem finite_mult_product (y w : ℕ → ℝ) (N : ℕ)
    (hw : ∀ j<N, 0≤w j)
    (h : ∀ j<N, y (j+1) ≤ w j*y j) :
    y N ≤ (∏ j ∈ Finset.range N,w j)*y 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hx := ih (fun j hj => hw j (Nat.lt_trans hj (Nat.lt_succ_self N)))
      (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self N)))
    calc
      y (N+1) ≤ w N*y N := h N (Nat.lt_succ_self N)
      _ ≤ w N*((∏ j ∈ Finset.range N,w j)*y 0) :=
        mul_le_mul_of_nonneg_left hx (hw N (Nat.lt_succ_self N))
      _ = (∏ j ∈ Finset.range (N+1),w j)*y 0 := by
        rw [Finset.prod_range_succ]
        ring

theorem actual_variable_physical_product (a b w y : ℕ → ℝ) (N : ℕ) (D : ℝ)
    (ha : ∀ j, 0<a j) (hb : ∀ j, 0<b j) (hw : ∀ j<N, 0≤w j) (hy : 0≤y 0)
    (h : ∀ j<N, y (j+1) ≤ (a (j+1)/a j)*(b j/b (j+1))*w j*y j)
    (hbudget : (∏ j ∈ Finset.range N,w j)≤D) :
    y N ≤ D*(a N/a 0)*(b 0/b N)*y 0 := by
  let Y : ℕ → ℝ := fun j => b j/a j*y j
  have hstep : ∀ j<N, Y (j+1)≤w j*Y j := by
    intro j hj
    exact adjacent_product _ _ _ _ _ _ _ (ha j) (ha (j+1)) (hb j) (hb (j+1)) (h j hj)
  have hY0 : 0≤Y 0 := mul_nonneg (div_nonneg (hb 0).le (ha 0).le) hy
  have h' : Y N≤D*Y 0 :=
    (finite_mult_product Y w N hw hstep).trans (mul_le_mul_of_nonneg_right hbudget hY0)
  have hh := mul_le_mul_of_nonneg_left h' (div_nonneg (ha N).le (hb N).le)
  change a N/b N*(b N/a N*y N)≤a N/b N*(D*(b 0/a 0*y 0)) at hh
  have hl : a N/b N*(b N/a N*y N)=y N := by
    field_simp [(ha N).ne', (hb N).ne']
  have hr : a N/b N*(D*(b 0/a 0*y 0))=D*(a N/a 0)*(b 0/b N)*y 0 := by field_simp
  rwa [hl,hr] at hh

end OriginalActualVariableProductMul



namespace OriginalActualVariableNativeSlot
open scoped Matrix BigOperators
open OriginalActualVariableReset
/-- Actual adjacent matrices on the literal native site-spin-color slots.
The analytic physical history supplies the six fields at each level,
including the actual projected square roots and wave/read normalization. -/
structure PhysicalHistory (n : ℕ → ℕ) where
  spacing : ℕ → ℝ
  beta : ℕ → ℝ
  openE : (j : ℕ) → Matrix (Slot (n (j+1))) (Slot (n j)) ℂ
  rootF : (j : ℕ) → Matrix (Slot (n (j+1))) (Slot (n (j+1))) ℂ
  metricF : (j : ℕ) → Matrix (Slot (n (j+1))) (Slot (n (j+1))) ℂ
  rootG : (j : ℕ) → Matrix (Slot (n j)) (Slot (n j)) ℂ
  band : (j : ℕ) → Matrix (Slot (n j)) (Slot (n j)) ℂ
  chirality : Bool
  resetA : ℕ → ℂ
  resetB : ℕ → ℂ
  resetNorm : ℕ → ℝ
  wave : ℕ → ℝ

noncomputable def physicalMeasured {n : ℕ → ℕ} (h : PhysicalHistory n)
    (j : ℕ) : Matrix (Slot (n (j+1))) (Slot (n j)) ℂ :=
  OriginalActualProjectedGram.measuredAdj
    ((h.spacing (j+1)/h.spacing j : ℝ) : ℂ)
    (h.openE j) (h.rootF j) (h.rootG j)

noncomputable def physicalRow {n : ℕ → ℕ} (h : PhysicalHistory n)
    (v : Slot (n 0) → ℂ) : (j : ℕ) → Slot (n j) → ℂ
  | 0 => v
  | j+1 => actualStep (physicalMeasured h j) h.chirality
      (h.resetA j) (h.resetB j) (h.resetNorm j) (h.wave j) (physicalRow h v j)

noncomputable def physicalWeight {n : ℕ → ℕ} (h : PhysicalHistory n) (j : ℕ) : ℝ :=
  (h.resetNorm j*h.resetNorm j)⁻¹ * Real.exp (h.wave j) * (h.beta (j+1)/h.beta j)

theorem actual_weight_unfold {n : ℕ → ℕ} (h : PhysicalHistory n) (j : ℕ)
    (hb : ∀ j, 0<h.beta j) :
    (h.beta j/h.beta (j+1))*physicalWeight h j =
      (h.resetNorm j*h.resetNorm j)⁻¹ * Real.exp (h.wave j) := by
  have hh : (h.beta j/h.beta (j+1))*(h.beta (j+1)/h.beta j) = 1 := by
    field_simp [(hb j).ne', (hb (j+1)).ne']
  unfold physicalWeight
  calc
    _ = ((h.beta j/h.beta (j+1))*(h.beta (j+1)/h.beta j))*
        ((h.resetNorm j*h.resetNorm j)⁻¹ * Real.exp (h.wave j)) := by ring
    _ = _ := by rw [hh, one_mul]

theorem actual_native_history_upper_product {n : ℕ → ℕ} (h : PhysicalHistory n)
    (v : Slot (n 0) → ℂ) (N : ℕ) (D : ℝ)
    (ha : ∀ j, 0<h.spacing j) (hb : ∀ j, 0<h.beta j) (hr : ∀ j, 0<h.resetNorm j)
    (hs : ∀ j<N, rhoSq (h.resetA j) (h.resetB j)=h.resetNorm j*h.resetNorm j)
    (hf : ∀ j<N, (h.rootF j)ᴴ=h.rootF j)
    (hw : ∀ j<N, h.rootF j*h.rootF j=h.metricF j)
    (hg : ∀ j<N, (h.rootG j)ᴴ=h.rootG j)
    (hgram : ∀ j<N, h.rootG j * OriginalActualProjectedGram.fineGram
      ((h.spacing (j+1)/h.spacing j : ℝ) : ℂ) (h.openE j) (h.metricF j) *
      h.rootG j = h.band j)
    (hp : ∀ j<N, (h.band j)ᴴ=h.band j)
    (hi : ∀ j<N, h.band j*h.band j=h.band j)
    (hbudget : ∏ j ∈ Finset.range N, physicalWeight h j ≤ D) :
    OriginalActualProjectedGram.countSq (physicalRow h v N) ≤
      D*(h.spacing N/h.spacing 0)*(h.beta 0/h.beta N)*
      OriginalActualProjectedGram.countSq v := by
  let y : ℕ → ℝ := fun j => OriginalActualProjectedGram.countSq (physicalRow h v j)
  have hy : 0≤y 0 := OriginalActualProjectedGram.count_nonneg _
  have hW : ∀ j<N, 0≤physicalWeight h j := by
    intro j _
    unfold physicalWeight
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (hr j).le (hr j).le))
      (Real.exp_pos _).le) (div_nonneg (hb (j+1)).le (hb j).le)
  have hstep : ∀ j<N, y (j+1) ≤ (h.spacing (j+1)/h.spacing j)*
      (h.beta j/h.beta (j+1))*physicalWeight h j*y j := by
    intro j hj
    rw [mul_assoc (h.spacing (j+1)/h.spacing j), actual_weight_unfold h j hb]
    exact actual_native_variable_step (h.openE j) (h.rootF j) (h.metricF j)
      (h.rootG j) (h.band j) (h.spacing (j+1)/h.spacing j)
      (h.resetNorm j) (h.wave j) h.chirality (h.resetA j) (h.resetB j) _
      (div_nonneg (ha (j+1)).le (ha j).le) (hs j hj) (hr j).ne'
      (hf j hj) (hw j hj) (hg j hj) (hgram j hj) (hp j hj) (hi j hj)
  exact OriginalActualVariableProductMul.actual_variable_physical_product
    h.spacing h.beta (physicalWeight h) y N D ha hb hW hy hstep hbudget


end OriginalActualVariableNativeSlot


/- Original actual variable projected measured row scalar.
   w_j = r_j^-2 exp(z_j) β_(j+1)/β_j.
   Actual Tangent supplies sum log λ drift; original Return supplies
   literal shared W_hat endpoint and local remainder.
   This is exact finite native scalar budget, not an analytic
   all-array generation theorem. -/
namespace OriginalActualVariableTangentScalar
open scoped BigOperators

noncomputable def physicalWeight (r z b b' : ℝ) : ℝ :=
  (r*r)⁻¹ * Real.exp z * (b'/b)

theorem physical_weight_exp (r z b b' : ℝ)
    (hr : 0<r) (hb : 0<b) (hb' : 0<b') :
    physicalWeight r z b b' =
      Real.exp ((z-Real.log (r*r))+(Real.log b'-Real.log b)) := by
  unfold physicalWeight
  rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log (mul_pos hr hr),
    Real.exp_log hb', Real.exp_log hb]
  ring

theorem sum_adjacent (f : ℕ→ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f j-f (j+1))) = f 0-f N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_adjacent_rev (f : ℕ→ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, (f (j+1)-f j)) = f N-f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem exp_finite_product (e : ℕ→ℝ) (N : ℕ) :
    (∏ j ∈ Finset.range N, Real.exp (e j)) = Real.exp (∑ j ∈ Finset.range N, e j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.prod_range_succ, ih, Finset.sum_range_succ, Real.exp_add]

/-- Exact local Return identity on the same actual adjacent branch
    and actual Tangent running log product across every joint. -/
theorem actual_tangent_weight_budget (r z b lam q err : ℕ→ℝ) (N : ℕ)
    (B C E : ℝ) (hr : ∀ j,0<r j) (hb : ∀ j,0<b j)
    (hloc : ∀ j<N, z j-Real.log (r j*r j) =
      -Real.log (lam j)+2*(q j-q (j+1))+err j)
    (htan : Real.log (b N)-Real.log (b 0)-
      (∑ j ∈ Finset.range N, Real.log (lam j)) ≤ B)
    (hq : 2*(q 0-q N)≤C) (he : (∑ j ∈ Finset.range N, err j)≤E) :
    (∏ j ∈ Finset.range N, physicalWeight (r j) (z j) (b j) (b (j+1)))≤
      Real.exp (B+C+E) := by
  let d : ℕ→ℝ := fun j => (z j-Real.log (r j*r j))+(Real.log (b (j+1))-Real.log (b j))
  have hp : (∏ j ∈ Finset.range N, physicalWeight (r j) (z j) (b j) (b (j+1)))=
      ∏ j ∈ Finset.range N, Real.exp (d j) := by
    apply Finset.prod_congr rfl
    intro j _
    exact physical_weight_exp _ _ _ _ (hr j) (hb j) (hb (j+1))
  rw [hp,exp_finite_product]
  apply Real.exp_le_exp.mpr
  have hsum : (∑ j ∈ Finset.range N,(z j-Real.log (r j*r j))) =
      ∑ j ∈ Finset.range N, (-Real.log (lam j)+2*(q j-q (j+1))+err j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hloc j (Finset.mem_range.mp hj)
  dsimp only [d]
  rw [Finset.sum_add_distrib,hsum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_neg_distrib,← Finset.mul_sum, sum_adjacent q N,
    sum_adjacent_rev (fun j => Real.log (b j)) N]
  linarith

/-- Actual tested quaternionic reset block I+Y. Its squared norm
    is |1+a|²+|b|², and the logarithmic correction has an explicit
    one-sided quadratic budget. Normalized Weyl trace = Re a. -/
theorem actual_tested_reset_log_budget (a b : ℂ)
    (hsmall : Complex.normSq a+Complex.normSq b ≤ 1)
    (hlogcap : |2*a.re+Complex.normSq a+Complex.normSq b| ≤ 1/2) :
    -Real.log (Complex.normSq (1+a)+Complex.normSq b) ≤
      -2*a.re+20*(Complex.normSq a+Complex.normSq b) := by
  let d := Complex.normSq a+Complex.normSq b
  let u := 2*a.re+d
  have hd : 0≤d := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hd1 : d≤1 := hsmall
  have hu : |u|≤1/2 := by simpa [u,d,add_assoc] using hlogcap
  have huL : -(1/2:ℝ)≤u := (abs_le.mp hu).1
  have hpos : 0<1+u := by linarith
  have hρ : Complex.normSq (1+a)+Complex.normSq b=1+u := by
    simp [u,d,Complex.normSq_apply,Complex.add_re,Complex.add_im]
    ring
  rw [hρ]
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  have hfrac : (1+u)⁻¹-1 = -u+u^2/(1+u) := by
    field_simp [hpos.ne']
    ring
  have hfrac2 : u^2/(1+u) ≤ 2*u^2 := by
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1+2*u by linarith)]
  have hrea : a.re^2≤d := by
    unfold d
    rw [Complex.normSq_apply a,Complex.normSq_apply b]
    nlinarith [sq_nonneg a.im,sq_nonneg b.re,sq_nonneg b.im]
  have hdsq : d^2≤d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
  have husq : u^2≤10*d := by
    dsimp [u]
    nlinarith [sq_nonneg (2*a.re-d)]
  have hlog' : -Real.log (1+u) ≤ -u+2*u^2 := by linarith
  change -Real.log (1+u) ≤ -2*a.re+20*d
  dsimp [u] at hlog'
  nlinarith

end OriginalActualVariableTangentScalar

namespace OriginalActualVariableNativeSlot
open scoped Matrix BigOperators
open OriginalActualVariableReset

/-- Actual original U08 typed measured history with the true
    local Return and same-law variable Tangent scalar source
    replacing the abstract scalar product budget. No supplied
    row-norm or independent product prefactor. -/
theorem actual_native_history_tangent_product {n : ℕ → ℕ} (h : PhysicalHistory n)
    (v : Slot (n 0)→ℂ) (lam q err : ℕ→ℝ) (N : ℕ) (D C E : ℝ)
    (ha : ∀ j, 0<h.spacing j) (hb : ∀ j, 0<h.beta j) (hr : ∀ j, 0<h.resetNorm j)
    (hs : ∀ j<N, rhoSq (h.resetA j) (h.resetB j)=h.resetNorm j*h.resetNorm j)
    (hf : ∀ j<N, (h.rootF j)ᴴ=h.rootF j)
    (hw : ∀ j<N, h.rootF j*h.rootF j=h.metricF j)
    (hg : ∀ j<N, (h.rootG j)ᴴ=h.rootG j)
    (hgram : ∀ j<N, h.rootG j * OriginalActualProjectedGram.fineGram
      ((h.spacing (j+1)/h.spacing j : ℝ) : ℂ) (h.openE j) (h.metricF j) *
      h.rootG j = h.band j)
    (hp : ∀ j<N, (h.band j)ᴴ=h.band j)
    (hi : ∀ j<N, h.band j*h.band j=h.band j)
    (hloc : ∀ j<N, h.wave j-Real.log (h.resetNorm j*h.resetNorm j) =
      -Real.log (lam j)+2*(q j-q (j+1))+err j)
    (htan : Real.log (h.beta N)-Real.log (h.beta 0)-
      (∑ j ∈ Finset.range N, Real.log (lam j)) ≤ D)
    (hq : 2*(q 0-q N)≤C)
    (he : (∑ j ∈ Finset.range N, err j)≤E) :
    OriginalActualProjectedGram.countSq (physicalRow h v N) ≤
      Real.exp (D+C+E)*(h.spacing N/h.spacing 0)*(h.beta 0/h.beta N)*
      OriginalActualProjectedGram.countSq v := by
  apply actual_native_history_upper_product h v N (Real.exp (D+C+E)) ha hb hr
    hs hf hw hg hgram hp hi
  exact OriginalActualVariableTangentScalar.actual_tangent_weight_budget
    h.resetNorm h.wave h.beta lam q err N D C E hr hb hloc htan hq he

#print axioms actual_native_history_tangent_product
end OriginalActualVariableNativeSlot
