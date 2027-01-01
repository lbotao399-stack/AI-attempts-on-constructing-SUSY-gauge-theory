import NativeFlow.Lattice

/-! The unit change preserves gauge invariance, positive weights and the charge, and acts separately on every ordered word. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap LatticeDag.Symmetry LatticeCharacter
namespace NativeFlow

theorem gauge (a : ℝ) (u : SU2) (P : Raw) :
    turn u (scaled a P) = scaled a (turn u P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    simp only [letter,map_smul,turn_ι,map_sum,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  | mul P Q h k => simp only [map_mul,h,k]
  | add P Q h k => simp only [map_add,h,k]

theorem charge (a : ℝ) (P : Raw) :
    rawQuarter (scaled a P) = scaled a (rawQuarter P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p => rw [letter,map_smul,rawQuarter_gen,map_smul,letter,smul_comm]
  | mul P Q h k => simp only [map_mul,h,k]
  | add P Q h k => simp only [map_add,h,k]

theorem lattice_mem {a : ℝ} (ha : 0 < a) {n : ℕ} {P : Raw} (h : P ∈ polyDim n) :
    scaled a P ∈ polyDim n := by
  refine ⟨?_,fun u => by rw [gauge,h.2]⟩
  have g := h.1
  clear h
  induction g using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ e f => rw [map_add]; exact add_mem e f
  | smul c x _ e => rw [map_smul]; exact Submodule.smul_mem _ _ e
  | mem x hx =>
    obtain ⟨l,h0,hw,rfl⟩ := hx
    rw [letters ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,h0,hw,rfl⟩)

theorem per_word {a : ℝ} (ha : 0 < a) (l : List Factor) (P : Raw) :
    coeffL l (scaled a P) = lengthPower a (wordWeight l) * coeffL l P := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    rw [letters ha,map_smul,smul_eq_mul]
    by_cases e : w = l
    · rw [e]
    · rw [show coeffL l (word w) = 0 from (coeff_word l w).trans (if_neg e),
        mul_zero,mul_zero]
  | zero => simp
  | add x y _ _ e f => rw [map_add,map_add,e,f,map_add,mul_add]
  | smul c x _ e => rw [map_smul,map_smul,e,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem per_norm {a : ℝ} (ha : 0 < a) (l : List Factor) (P : Raw) :
    ‖coeff l (scaled a P)‖ = a ^ ((wordWeight l:ℝ)/2) * ‖coeff l P‖ := by
  change ‖coeffL l (scaled a P)‖ = _ * ‖coeffL l P‖
  rw [per_word ha,norm_mul,lengthPower,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos ha _)]

end NativeFlow

#print axioms NativeFlow.gauge
#print axioms NativeFlow.charge
#print axioms NativeFlow.lattice_mem
#print axioms NativeFlow.per_word
#print axioms NativeFlow.per_norm
