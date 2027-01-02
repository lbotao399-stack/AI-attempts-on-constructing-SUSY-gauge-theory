import Cutoff.Native
import Paper.Bilinear

/-! # No contact across two independent exterior factors -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {K : Matrix n n ℂ} (h : Kᵀ = -K)

lemma contraction_mul (K : Matrix n n ℂ) (i : n) (x y : Grass n) :
    contraction K i (x * y) = x * contraction K i y +
      contraction K i x * subst (-1 : Matrix n n ℂ) y := by
  simp only [contraction_sum,deriv_mul,smul_add,sum_add_distrib,sum_mul,
    Finset.mul_sum,smul_mul_assoc,mul_smul_comm]

lemma contraction_single (K : Matrix n n ℂ) (i j : n) :
    contraction K i (gen j) = K j i • (1 : Grass n) := by
  simpa [contraction_sum,deriv_one] using contraction_gen K i j 1

lemma wick_single (i : n) : wick h (gen i) = gen i := by
  simpa [wick_one,contraction_sum,deriv_one] using wick_step h 1 i

lemma wick_generator {x : Grass n} (i : n) (p : contraction K i x = 0) :
    wick h (x * gen i) = wick h x * wick h (gen i) := by
  rw [wick_step,contraction_wick,p,map_zero,add_zero,wick_single]

lemma wick_two {x : Grass n} (i j : n) (p : contraction K i x = 0) (q : contraction K j x = 0) :
    wick h (x * (gen i * gen j)) = wick h x * wick h (gen i * gen j) := by
  rw [← mul_assoc,wick_step,wick_generator h i p,wick_single,contraction_gen,contraction_wick,
    q,map_zero,zero_mul,sub_zero,wick_pair,mul_add,mul_smul_comm,mul_one,mul_assoc]

lemma wick_times {x : Grass n} (l : List n) (q : ∀ i ∈ l, contraction K i x = 0) :
    wick h (x * Paper.word l) = wick h x * wick h (Paper.word l) := by
  induction l using List.reverseRecOn with
  | nil => simp [Paper.word,wick_one]
  | append_singleton l i ih =>
    have e := q i (List.mem_append_right _ (List.mem_singleton_self _))
    rw [word_append,word_single,← mul_assoc,wick_step,ih (fun _ t => q _ (List.mem_append_left _ t)),
      contraction_mul,contraction_wick h K i x,e,map_zero,zero_mul,add_zero,wick_step,mul_add,mul_assoc]

end Paper.CutComparison
end

/-! ## Only fields at the same fermion site have a contact -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) (x : Lattice N)

lemma generator_eq (i : Component N) : gluino i = gen i := rfl

lemma far_generator (i j : Component N) (d : j.1 ≠ i.1) :
    contraction (onSpin chargeConj) i (gen j) = 0 := by
  rw [contraction_single]
  simp [onSpin,d]

lemma far_field (i : Component N) (d : x ≠ i.1) (l : Field) :
    contraction (onSpin chargeConj) i (latticeField x U l) = 0 := by
  have w (α : Fin 4) (c : Fin 3) := far_generator i (x,α,c) d
  have o : contraction (onSpin chargeConj) i 1 = 0 := by simp [contraction_sum,deriv_one]
  cases l <;> simp only [latticeField,generator_eq,map_sub,map_sum,map_smul,map_nsmul,
    contraction_mul,w,o,mul_zero,zero_mul,zero_add,smul_zero,sum_const_zero,sub_zero]

lemma wick_field_mul {p : Grassmann N}
    (q : ∀ i : Component N, i.1 = x → contraction (onSpin chargeConj) i p = 0)
    (l : Field) :
    wick charge_transpose (p * latticeField x U l) =
      wick charge_transpose p * wick charge_transpose (latticeField x U l) := by
  have a (α : Fin 4) (c : Fin 3) := wick_generator charge_transpose (x,α,c) (q _ rfl)
  have b (α β : Fin 4) (c : Fin 3) :=
    wick_two charge_transpose (x,α,c) (x,β,c) (q _ rfl) (q _ rfl)
  cases l <;> simp only [latticeField,generator_eq,mul_sub,Finset.mul_sum,mul_smul_comm,
    map_sum,map_smul,map_sub,map_nsmul,wick_one,mul_one,a,b]

end Paper.CutComparison
end

/-! ## All ordered renormalized fields at distinct sites retain their product order -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) {m : ℕ} (Z : Matrix Field Field ℂ)
    (l : Fin m → Field) (x : Fin m → Lattice N)

lemma far_insertion (i : Component N) (d : ∀ j, x j ≠ i.1) :
    contraction (onSpin chargeConj) i (insertion Z l x U) = 0 := by
  induction m with
  | zero => simp [insertion,contraction_sum,deriv_one]
  | succ m ih =>
    have w := ih (fun j => l j.castSucc) (fun j => x j.castSucc) (fun j => d _)
    unfold insertion at *
    rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
      contraction_mul,w,zero_mul,add_zero,map_sum]
    simp only [map_smul,far_field U _ i (d _),smul_zero,sum_const_zero,mul_zero]

theorem separated_wick (d : Function.Injective x) :
    wick charge_transpose (insertion Z l x U) =
      (List.ofFn fun j => ∑ b, Z (l j) b • wick charge_transpose (latticeField (x j) U b)).prod := by
  induction m with
  | zero => simp [insertion,wick_one]
  | succ m ih =>
    let y : Fin m → Lattice N := fun j => x j.castSucc
    let r : Fin m → Field := fun j => l j.castSucc
    have v := ih r y (d.comp (Fin.castSucc_injective m))
    have q (i : Component N) (h : i.1 = x (Fin.last m)) :
        contraction (onSpin chargeConj) i (insertion Z r y U) = 0 :=
      far_insertion U Z r y i fun j c => Fin.castSucc_ne_last j (d (c.trans h))
    unfold insertion
    rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
      Finset.mul_sum,map_sum]
    conv_rhs => rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton,
      Finset.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_smul_comm,map_smul,mul_smul_comm]
    erw [wick_field_mul U _ q b,v]

theorem separated_marks (k : Lattice N) (d : Function.Injective x) :
    contactMark k (insertion Z l x U) =
      (List.ofFn fun j => ∑ b, Z (l j) b • contactMark k (latticeField (x j) U b)).prod := by
  change nativeSource k (wick charge_transpose (insertion Z l x U)) = _
  rw [separated_wick U Z l x d,map_list_prod,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,map_sum]
  exact sum_congr rfl fun _ _ => map_smul _ _ _

end Paper.CutComparison
end

/-! ## The projected physical letter has support on a single fermion site -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree

lemma bridge_local (k : Lattice N) (i : Component N) (j : Single N)
    (p : i.1 ≠ j.1.1) : singleBridge k j i = 0 := by
  change bridge k (helix N j) i = 0
  rw [bridge,move,mul_diagonal,Index.Section.spread,Matrix.of_apply,
    if_neg (show (helix N j).1 ≠ i.1 from Ne.symm p),zero_mul]

lemma spot_local (v : Site N → Lat.Vect) (i j : Single N) (p : i.1.1 ≠ j.1.1) :
    spotC v i j = 0 := by
  change Cfield v (helix N i) (helix N j) = 0
  rw [Cfield,jump_apply]
  exact if_neg p

lemma reference_local (v : Site N → Lat.Vect) (i j : Single N) (p : i.1.1 ≠ j.1.1) :
    referenceMap (Tset N) (spotC v) i j = 0 := by
  have d : i ≠ j := fun e => p (congrArg (fun z : Single N => z.1.1) e)
  rw [reference_row]
  split
  · rw [spot_local v i j p,neg_zero]
  · rw [Matrix.one_apply,if_neg d]

lemma native_local (k : Lattice N) (i : Component N) (j : Single N) (p : i.1 ≠ j.1.1) :
    nativeRows k i j = 0 := by
  rw [nativeRows,Matrix.mul_apply]
  refine sum_eq_zero fun u _ => ?_
  by_cases q : i.1 = u.1.1
  · rw [reference_local _ u j (q ▸ p),mul_zero]
  · simp [conjTranspose_apply,bridge_local k i u q]

theorem native_fine (k : Lattice N) (i : Component N) (t : Finset (Single N))
    (h : ∀ j : Single N, i.1 = j.1.1 → j ∈ t) :
    Fine (Tset N) t true (nativeSource k (gen i)) := by
  rw [nativeSource,AlgHom.comp_apply,subst_gen,map_sum]
  refine Fine.sumF _ _ fun j _ => ?_
  rw [map_smul,native_gen]
  by_cases p : i.1 = j.1.1
  · exact (Fine.seed j (h j p)).scale _
  rw [native_local k i j p,zero_smul]
  exact .empty _

end Paper.CutComparison
end

/-! ## The constant six cancels the entire self-contact of either bilinear -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

open YM.Lattice YM.CF.Lat YM.CF.Index.Section YM.CF.SU YM.CF.SU.Pair
open YM.CF.Cube YM.CF.Tulip YM.CF.Dial
variable {N : ℕ+}
open YM.CF.Spire YM.CF.Reed YM.CF.Scree
open Paper.FermionFiber
variable (U : GaugeField (N*2)) (x : Lattice N)

lemma pair_here (α β : Fin 4) (c : Fin 3) :
    onSpin chargeConj (x,α,c) (x,β,c) = -chargeConj β α := by
  have e : chargeConj α β = -chargeConj β α := congrFun (congrFun charge_skew β) α
  simpa [onSpin] using e

theorem wick_plain (u : Bool) :
    wick charge_transpose (plainBilinear x u) = plainBilinear x u + (6:ℂ) • (1 : Grassmann N) := by
  have a := six u
  simp only [smul_add,smul_smul] at a
  unfold plainBilinear
  simp only [generator_eq,map_sum,map_smul,wick_pair,pair_here,smul_add,sum_add_distrib,
    smul_smul,mul_neg,sum_neg_distrib,← Finset.sum_smul,a,neg_neg]

theorem mark_bilinear (k : Lattice N) (u : Bool) :
    contactMark k (latticeField x U (.bilinear u)) = nativeSource k (plainBilinear x u) := by
  change nativeSource k (wick charge_transpose (plainBilinear x u - (6:ℕ) • 1)) = _
  rw [map_sub,wick_plain,map_nsmul,wick_one,← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

theorem mark_strength (k : Lattice N) (ρ σ α : Fin 4) :
    contactMark k (latticeField x U (.strength ρ σ α)) =
      nativeSource k (latticeField x U (.strength ρ σ α)) := by
  change nativeSource k (wick charge_transpose (latticeField x U (.strength ρ σ α))) = _
  simp only [latticeField,map_sum,map_smul,generator_eq,wick_single]

end Paper.CutComparison
end

/-! ## Exact covariance of Wick contacts, including rectangular restriction to a region -/
noncomputable section
namespace Paper.CutComparison
open MeasureTheory Filter Matrix YM.CF YM.CF.Fock Finset
open scoped Topology Matrix.Norms.L2Operator ComplexOrder Kronecker InnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {l : Type*} [Fintype l] [DecidableEq l]
variable (R : Matrix l n ℂ) {K : Matrix n n ℂ} {H : Matrix l l ℂ}
    (h : Kᵀ = -K) (g : Hᵀ = -H) (v : R * K * Rᵀ = H)

lemma contraction_map (i : l) (x : Grass l) :
    ∑ j, R i j • contraction K j (subst R x) =
      subst R (contraction (R * K * Rᵀ) i x) := by
  simp only [contraction_sum,chain_right,Finset.smul_sum,map_sum,map_smul,
    Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.sum_smul,smul_smul]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
  congr 1
  ring

include v in
theorem wick_map (x : Grass l) : wick h (subst R x) = subst R (wick g x) := by
  induction x using grass_induction with
  | one => rw [map_one,wick_one,wick_one,map_one]
  | add _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul _ _ hx => rw [map_smul,map_smul,map_smul,map_smul,hx]
  | mul x i hx =>
    rw [map_mul,subst_gen,Finset.mul_sum,map_sum]
    simp only [mul_smul_comm,map_smul,wick_step,hx,smul_add,sum_add_distrib,
      contraction_map,v,map_add,map_mul,subst_gen,Finset.mul_sum]

omit [DecidableEq n] [Fintype l] [DecidableEq l] in
lemma skew_pull (h : Kᵀ = -K) : (R * K * Rᵀ)ᵀ = -(R * K * Rᵀ) := by
  rw [transpose_mul,transpose_mul,transpose_transpose,h,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.mul_assoc]

end Paper.CutComparison
end
