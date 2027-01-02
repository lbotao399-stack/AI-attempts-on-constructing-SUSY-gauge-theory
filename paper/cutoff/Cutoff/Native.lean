import Cutoff.Contacts
import YM.CF.Reed.Dance
import YM.CF.Spire.Stand
import Cutoff.Ordered

/-! # Exterior lift of the native anticommuting letters -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable {l : Type*} [Fintype l] [DecidableEq l]
open YM.CF.Pastry YM.CF.Reed

def polynomialVector (v : Poly l n) : (l → ℂ) →ₗ[ℂ] FC n where
  toFun x := ∑ i, x i • v.term i
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

omit [DecidableEq l] in
lemma polynomial_square (v : Poly l n) (x : l → ℂ) :
    polynomialVector v x * polynomialVector v x = 0 := by
  have h : antiB (polynomialVector v x) (polynomialVector v x) = 0 := by
    change antiB (∑ i, x i • v.term i) (∑ i, x i • v.term i) = 0
    rw [antiB_sum]
    simp only [antiB_sum',antiB_smul,antiB_smul',v.anti,smul_zero,sum_const_zero]
  ext i j
  exact add_self_eq_zero.mp (Matrix.ext_iff.mpr h i j)

def nativePoly (v : Poly l n) : Grass l →ₐ[ℂ] FC n :=
  ExteriorAlgebra.lift ℂ ⟨polynomialVector v,polynomial_square v⟩

lemma native_gen (v : Poly l n) (i : l) : nativePoly v (gen i) = v.term i := by
  rw [nativePoly,gen,ExteriorAlgebra.lift_ι_apply]
  simp [polynomialVector,Pi.single_apply,ite_smul]

lemma native_word (v : Poly l n) (w : List l) :
    nativePoly v (w.map gen).prod = wordF v w := by
  simp [map_list_prod,wordF,List.map_map,Function.comp_def,native_gen]

end Paper.CutComparison
end

/-! ## Agreement with the native ordered evaluation and chiral Gaussian -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
open YM.CF.Pastry YM.CF.Reed

lemma exterior_plain (x : Grass n) : Plain (nativePoly (cane n) x) := by
  induction x using grass_induction with
  | one => rw [map_one]; exact Absorb.one
  | add _ _ hx hy => rw [map_add]; exact hx.sum hy
  | smul c _ hx => rw [map_smul]; exact hx.scale c
  | mul x i hx =>
    rw [map_mul,native_gen]
    exact hx.times (Absorb.blade (mem_univ i))

lemma native_eval {m : Type*} [LinearOrder m] [Fintype m] (v : Poly n m) (x : Grass n) :
    v.eval (nativePoly (cane n) x) = nativePoly v x := by
  induction x using grass_induction with
  | one => rw [map_one,Poly.eval_one,map_one]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul c _ hx => rw [map_smul,map_smul,map_smul,hx]
  | mul x i hx =>
    rw [map_mul,Absorb.eval (exterior_plain x) (exterior_plain (gen i)),hx,map_mul,native_gen,
      native_gen]
    exact congrArg (nativePoly v x * ·) (eval_blade v i)

theorem native_chiral (U : Op n) (s t : Finset n) (x : Grass n) :
    spell (syms s) U s t (nativePoly (cane n) x) =
      inner ℂ (basisKet s) (acts (nativePoly (think s) x) (wedge U t)) := by
  rw [moment U s t _ (exterior_plain x),native_eval]

end Paper.CutComparison
end

/-! ## Actual projected generator in the occupied reference basis -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
open YM.CF.Pastry YM.CF.Reed
variable (s : Finset n) (C : Op n)

def referenceMap : Op n := -(cutM s * C) + (1 - cutM s)

def projected : Grass n →ₐ[ℂ] FC n := (nativePoly (think s)).comp (subst (referenceMap s C))

lemma reference_row (i j : n) :
    referenceMap s C i j = if i ∈ s then -C i j else (1 : Op n) i j := by
  by_cases h : i ∈ s <;> by_cases d : i = j <;>
    simp [referenceMap,cutM,Matrix.one_apply,Matrix.diagonal_mul,h,d] <;>
    simp_all

lemma projected_gen (e : cutM s * C = C * (cutM s)ᵀ) (i : n) :
    projected s C (gen i) = if i ∈ s then -coupleRow C i else -takeF i := by
  rw [projected,AlgHom.comp_apply,subst_gen,map_sum]
  simp only [reference_row,map_smul,native_gen]
  by_cases h : i ∈ s
  · simp only [h,if_true,neg_smul,sum_neg_distrib,coupleRow]
    apply congrArg Neg.neg
    refine sum_congr rfl fun j _ => ?_
    by_cases d : j ∈ s
    · rw [show (think s).term j = put j from if_pos d]
    · rw [(no_cross s e h d).1,zero_smul,zero_smul]
  · simp only [h,if_false,Matrix.one_apply,ite_smul,one_smul,zero_smul,sum_ite_eq,
      mem_univ,if_true]
    exact if_neg h

lemma projected_kills (e : cutM s * C = C * (cutM s)ᵀ) (i : n) :
    projected s C (gen i) * lineOp (cutM s) = 0 := by
  rw [projected_gen s C e]
  split
  · next h => rw [Matrix.neg_mul,full_column s e h,neg_zero]
  · next h => rw [Matrix.neg_mul,empty_right s h,neg_zero]

end Paper.CutComparison
end

/-! ## Unitarity of the fixed change and the projected reference word -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [LinearOrder n] [Fintype n]
variable (s : Finset n) (C : Op n) (e : cutM s * C = C * (cutM s)ᵀ)
include e

lemma reference_unit (h : C ∈ unitary (Op n)) : referenceMap s C ∈ unitary (Op n) := by
  let Q := cutM s
  have d : Q * Q = Q := (cutM_idp s).isIdempotentElem
  have f : star Q = Q := (cutM_idp s).isSelfAdjoint
  have w : Q * C = C * Q := by simpa [Q,cutM] using e
  have z : Q * star C = star C * Q :=
    (Commute.star_right (x:=Q) (y:=C) (by rw [f]; exact w)).eq
  have t : star C * Q * C = Q := by
    rw [← z,Matrix.mul_assoc,h.1,Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff']
  change star (-(Q * C) + (1-Q)) * (-(Q * C) + (1-Q)) = 1
  rw [star_add,star_neg,star_sub,star_one,star_mul,f]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc,d]
  rw [Matrix.mul_assoc (star C) Q Q,d,t]
  abel

lemma projected_reference (x : Grass n) :
    projected s C x * lineOp (cutM s) = body x • lineOp (cutM s) := by
  induction x using grass_induction with
  | one => rw [map_one,map_one,Matrix.one_mul,one_smul]
  | add _ _ hx hy => rw [map_add,map_add,Matrix.add_mul,hx,hy,add_smul]
  | smul z _ hx => rw [map_smul,Matrix.smul_mul,hx,map_smul,smul_eq_mul,smul_smul]
  | mul _ i _ => rw [map_mul,Matrix.mul_assoc,projected_kills s C e,Matrix.mul_zero,
      map_mul,body_gen,mul_zero,zero_smul]

end Paper.CutComparison
end

/-! ## The native source of every ordered polynomial, on the actual reference bra -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree

/-- The fixed row map from physical slots to the original occupied and empty letters. -/
def nativeRows (k : Lattice N) : Matrix (Component N) (Single N) ℂ :=
  (-Complex.I • (singleBridge k)ᴴ) *
    referenceMap (Tset N) (spotC (fun _ : Site N => basisKet (default : Aux)))

def nativeSource (k : Lattice N) : Grassmann N →ₐ[ℂ] FC (Single N) :=
  (nativePoly (think (Tset N))).comp (subst (nativeRows k))

lemma native_split (k : Lattice N) (x : Grassmann N) :
    nativeSource k x = projected (Tset N) (spotC (fun _ : Site N => basisKet (default : Aux)))
      (subst (-Complex.I • (singleBridge k)ᴴ) x) := by
  rw [nativeSource,nativeRows,AlgHom.comp_apply,projected,AlgHom.comp_apply,subst_comp]

lemma raw_split (k : Lattice N) (x : Grassmann N) :
    orderedAction k x = rawAction (constant_skew N) (subst (-Complex.I • (singleBridge k)ᴴ) x) := by
  rw [orderedAction,AlgHom.comp_apply,rawAction,AlgHom.comp_apply,subst_comp,
    Matrix.mul_neg,Matrix.mul_one]

lemma reference_vector (N : ℕ+) : Sea (tickA N) (mateK N) := by
  let v := (fun _ : Site N => basisKet (default : Aux))
  have h : ∀ i, ‖v i‖ = 1 := fun i => by simp [v,basisKet]
  rw [← constB v h]
  exact paired_sea reference_plane (reference_intertwine v) (spot_unit v h) (starC v h)

theorem native_projection (k : Lattice N) (x : Grassmann N) :
    lineOp (tickA N) * orderedAction k x =
      lineOp (tickA N) * nativeSource k (wick charge_transpose x) := by
  let v := (fun _ : Site N => basisKet (default : Aux))
  have h : ∀ i, ‖v i‖ = 1 := fun i => by simp [v,basisKet]
  have e := reference_intertwine v
  have w := article_contraction k v h
  rw [touchP] at e w
  have j := projected_gen (Tset N) (spotC v) e
  rw [native_split,raw_split,touchP]
  exact contact_pullback _ _ (raw_pair (Tset N) (constant_skew N) e _ j)
    _ (raw_zero (Tset N) (constant_skew N) e _ j) _ w charge_transpose x

lemma beam_project (A : FC (Single N)) (v : Phys N) :
    beamZ N (acts (lineOp (tickA N) * A) v) = beamZ N (acts A v) := by
  rw [beamZ,beamZ,act_mul,← act_inner,(line_proj reference_plane).isSelfAdjoint,
    (reference_vector N).1]

theorem native_contacts (k : Lattice N) (x : Grassmann N) (v : Phys N) :
    beamZ N (acts (orderedAction k x) v) =
      beamZ N (acts (nativeSource k (wick charge_transpose x)) v) := by
  rw [← beam_project (orderedAction k x),native_projection,beam_project]

end Paper.CutComparison
end

/-! ## The inverse transform and reference pair, with no vacuum quotient -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma wick_zero (h : (0 : Matrix n n ℂ)ᵀ = -0) (x : Grass n) : wick h x = x := by
  induction x using grass_induction with
  | one => exact wick_one h
  | add _ _ hx hy => rw [map_add,hx,hy]
  | smul _ _ hx => rw [map_smul,hx]
  | mul _ _ hx => rw [wick_step,hx]; simp [contraction_sum]

lemma wick_cancel {K : Matrix n n ℂ} (h : Kᵀ = -K) (x : Grass n) :
    wick h (wick (K := -K) (by rw [transpose_neg,h]) x) = x := by
  rw [wick_compose]
  have z (T : Matrix n n ℂ) (p : Tᵀ = -T) (e : T = 0) : wick p x = x := by
    subst T
    exact wick_zero _ _
  exact z _ _ (add_neg_cancel _)

lemma wick_pair {K : Matrix n n ℂ} (h : Kᵀ = -K) (i j : n) :
    wick h (gen i * gen j) = gen i * gen j + K i j • (1 : Grass n) := by
  have f : wick h (gen i) = gen i := by
    simpa [wick_one,contraction_sum,deriv_one] using wick_step h 1 i
  rw [wick_step,f]
  congr 1
  simpa [contraction_sum,deriv_one] using contraction_gen K j i 1

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree

theorem native_inverse (k : Lattice N) (x : Grassmann N) (v : Phys N) :
    beamZ N (acts (nativeSource k x) v) =
      beamZ N (acts (orderedAction k
        (wick (K := -onSpin chargeConj) (by rw [transpose_neg,charge_transpose]) x)) v) := by
  rw [native_contacts,wick_cancel]

lemma native_reference (k : Lattice N) (x : Grassmann N) :
    beamZ N (acts (nativeSource k x) (mateK N)) = body x := by
  let v := (fun _ : Site N => basisKet (default : Aux))
  have e := reference_intertwine v
  have a := (reference_vector N).1
  have b := (reference_vector N).2
  have z : beamZ N (mateK N) = 1 := by rw [beamZ,inner_self_eq_norm_sq_to_K,b]; simp
  rw [touchP] at e a
  rw [native_split,← a,← act_mul,projected_reference _ _ e,body_subst,act_smul,a,beamZ,
    inner_smul_right,show inner ℂ (mateK N) (mateK N) = 1 from z,mul_one]

theorem raw_reference_pair (k : Lattice N) (i j : Component N) :
    beamZ N (acts (orderedAction k (gen i * gen j)) (mateK N)) = onSpin chargeConj i j := by
  rw [native_contacts,native_reference,wick_pair,map_add,map_mul,body_gen,zero_mul,zero_add,
    map_smul,map_one,smul_eq_mul,mul_one]

end Paper.CutComparison
end

/-! ## Isometry of the entire source map and the literal native word evaluation -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open YM.CF.Pastry

lemma native_rows_unit (k : Lattice N) :
    nativeRows k * (nativeRows k)ᴴ = 1 ∧ (nativeRows k)ᴴ * nativeRows k = 1 := by
  let v := (fun _ : Site N => basisKet (default : Aux))
  have h : ∀ i, ‖v i‖ = 1 := fun _ => by simp [v,basisKet]
  have e := reference_intertwine v
  rw [touchP] at e
  have q := reference_unit (Tset N) _ e (spot_unit v h)
  have b : (-Complex.I • (singleBridge k)ᴴ)ᴴ = Complex.I • singleBridge k := by
    rw [conjTranspose_smul,conjTranspose_conjTranspose]
    simp
  have q' : referenceMap (Tset N) (spotC v) * (referenceMap (Tset N) (spotC v))ᴴ = 1 := q.2
  unfold nativeRows
  rw [conjTranspose_mul,b]
  constructor
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (referenceMap _ _),q',Matrix.one_mul,source_left]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (Complex.I • singleBridge k),source_right,
      Matrix.one_mul]
    exact q.1

/-- A native polynomial composed with the fixed finite contact correction. -/
def contactMark (k : Lattice N) : Grassmann N →ₗ[ℂ] FC (Single N) :=
  (nativeSource k).toLinearMap.comp (wick charge_transpose)

theorem mark_evaluation (k : Lattice N) (x : Grassmann N) :
    contactMark k x =
      (think (Tset N)).eval (nativePoly (cane (Single N))
        (subst (nativeRows k) (wick charge_transpose x))) := by
  rw [native_eval]
  rfl

theorem mark_gaussian (k : Lattice N) (x : Grassmann N) (U : Op (Single N))
    (t : Finset (Single N)) :
    spell (syms (Tset N)) U (Tset N) t
      (nativePoly (cane (Single N)) (subst (nativeRows k) (wick charge_transpose x))) =
      inner ℂ (basisKet (Tset N)) (acts (contactMark k x) (wedge U t)) := by
  rw [native_chiral]
  rfl

lemma mark_read (k : Lattice N) (x : Grassmann N) (v : Phys N) :
    beamZ N (acts (contactMark k x) v) = beamZ N (acts (orderedAction k x) v) :=
  (native_contacts k x v).symm

end Paper.CutComparison
end
