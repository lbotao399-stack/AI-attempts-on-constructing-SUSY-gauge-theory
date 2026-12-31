import SectorGap.BlockSite

/-!
# Scaling by the exact engineering weight

Moving to lattice units and back gives the factor for each contracted
subsequence. Coefficient scaling holds also for mixed weights.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Wick

def unit (a s : ℝ) (w : ℕ) : ℂ := ((a ^ (s * w / 2) : ℝ) : ℂ)

def scaleBy (a s : ℝ) : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ (fun p => unit a s p.1.weight • FreeAlgebra.ι ℂ p)

theorem scaleBy_letter (a s : ℝ) (p : Factor) :
    scaleBy a s (FreeAlgebra.ι ℂ p) = unit a s p.1.weight • FreeAlgebra.ι ℂ p :=
  FreeAlgebra.lift_ι_apply _ _

variable {a : ℝ} (ha : 0 < a)
include ha

theorem scaleBy_word (s : ℝ) (l : List Factor) :
    scaleBy a s (word l) = unit a s (wordWeight l) • word l := by
  induction l with
  | nil => simp [unit,wordWeight,word_nil]
  | cons p l ih =>
    have r : unit a s (wordWeight (p :: l)) = unit a s p.1.weight * unit a s (wordWeight l) := by
      change unit a s (p.1.weight + wordWeight l) = _
      simp only [unit,Nat.cast_add,mul_add,add_div,Real.rpow_add ha,Complex.ofReal_mul]
    rw [r,word_cons,map_mul,scaleBy_letter,ih,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem scaleBy_coeff (s : ℝ) (l : List Factor) (P : Raw) :
    coeffL l (scaleBy a s P) = unit a s (wordWeight l) * coeffL l P := by
  induction mem_word P using Submodule.span_induction with
  | mem Q h =>
    obtain ⟨u,rfl⟩ := h
    rw [scaleBy_word ha,map_smul,smul_eq_mul]
    change _ * coeff l (word u) = _ * coeff l (word u)
    rw [coeff_word]
    split_ifs with d
    · rw [d]
    · simp
  | zero => simp
  | add A B _ _ h k => simp only [map_add,h,k,mul_add]
  | smul c A _ h => rw [map_smul,map_smul,map_smul,h,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem scaleBy_inv (s : ℝ) (P : Raw) : scaleBy a (-s) (scaleBy a s P) = P := by
  induction mem_word P using Submodule.span_induction with
  | mem Q h =>
    obtain ⟨l,rfl⟩ := h
    rw [scaleBy_word ha,map_smul,scaleBy_word ha,smul_smul]
    simp only [unit,← Complex.ofReal_mul,← Real.rpow_add ha,neg_mul,neg_div,add_neg_cancel,
      Real.rpow_zero,Complex.ofReal_one,one_smul]
  | zero => simp
  | add A B _ _ h k => rw [map_add,map_add,h,k]
  | smul c A _ h => rw [map_smul,map_smul,h]

theorem scaleBy_allowed {n : ℕ} (s : ℝ) {P : Raw} (h : P ∈ allowedSpace n) :
    scaleBy a s P ∈ allowedSpace n := by
  unfold allowedSpace at h
  induction h using Submodule.span_induction with
  | mem Q k =>
    obtain ⟨l,d,rfl⟩ := k
    rw [scaleBy_word ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,d,rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add A B _ _ h k => rw [map_add]; exact add_mem h k
  | smul c A _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

omit ha in
theorem poly_units {n : ℕ} [NeZero n] (a : ℝ) (U : Config n) (x : Site n) (P : Raw) :
    polyAt a U x P = site U x (scaleBy a (-1) P) := by
  suffices e : polyAt a U x = (site U x).comp (scaleBy a (-1)) by rw [e]; rfl
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply]
  rw [AlgHom.comp_apply,scaleBy_letter,map_smul,site_factor,polyAt,FreeAlgebra.lift_ι_apply]
  simp [unit]

omit ha in
theorem scaleBy_turn (a s : ℝ) (u : SU2) (P : Raw) :
    scaleBy a s (turn u P) = turn u (scaleBy a s P) := by
  suffices e : (scaleBy a s).comp (turn u) = (turn u).comp (scaleBy a s) by
    exact DFunLike.congr_fun e P
  apply FreeAlgebra.hom_ext
  funext p
  simp only [Function.comp_apply]
  rw [AlgHom.comp_apply,AlgHom.comp_apply,scaleBy_letter,map_smul,turn,FreeAlgebra.lift_ι_apply,
    map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul,scaleBy_letter,smul_comm]

end SectorGap.LocalOrder.Wick

#print axioms SectorGap.LocalOrder.Wick.scaleBy_word
#print axioms SectorGap.LocalOrder.Wick.scaleBy_coeff
#print axioms SectorGap.LocalOrder.Wick.scaleBy_inv
#print axioms SectorGap.LocalOrder.Wick.poly_units
#print axioms SectorGap.LocalOrder.Wick.scaleBy_turn
