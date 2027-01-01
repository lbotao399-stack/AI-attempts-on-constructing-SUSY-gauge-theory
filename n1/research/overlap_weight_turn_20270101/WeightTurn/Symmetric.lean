import WeightTurn.Spectrum

/-! Coefficient extraction commutes with complex-linear and conjugate-linear operations preserving one real dilation. This includes the actual antilinear order-reversing reflection. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

variable {σ : ℂ →+* ℂ}

theorem eigen_pick {n : ℕ} {P : Raw} (e : D P = (2:ℂ)^n • P) (m : ℕ) :
    piece m P = if n = m then P else 0 := by
  apply ext_coeff
  intro l
  rw [pick]
  have a := congrArg (coeffL l) e
  rw [coefficient,map_smul,smul_eq_mul] at a
  by_cases h : wordWeight l = n
  · rw [h]
    split <;> simp
  have z := (mul_eq_zero.mp (show ((2:ℂ)^(wordWeight l) - 2^n) * coeffL l P = 0 by
    rw [sub_mul,a,sub_self])).resolve_left (sub_ne_zero.mpr fun c => h (distinct c))
  split_ifs <;> simp [z]

theorem intertwine (F : Raw →ₛₗ[σ] Raw) (d : ∀ P, D (F P) = F (D P))
    (m : ℕ) (P : Raw) : piece m (F P) = F (piece m P) := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    have h : D (F (word w)) = (2:ℂ)^(wordWeight w) • F (word w) := by
      rw [d, D, on_word,map_smulₛₗ,map_pow,map_ofNat]
    rw [eigen_pick h,piece_word]
    split <;> simp
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | smul c _ _ a => rw [map_smulₛₗ,map_smul,a,map_smul,map_smulₛₗ]

theorem axial (m : ℕ) (P : Raw) :
    piece m (rawQuarter P) = rawQuarter (piece m P) := by
  apply intertwine rawQuarter.toLinearMap
  intro Q
  induction Q using FreeAlgebra.induction with
  | grade0 _ => simp only [AlgHom.toLinearMap_apply,AlgHom.commutes]
  | grade1 p =>
    simp only [AlgHom.toLinearMap_apply,rawQuarter_gen,D,on_letter,map_smul]
    exact smul_comm ..
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul P Q a b =>
    simp only [AlgHom.toLinearMap_apply,map_mul] at *
    rw [a,b]

end WeightTurn

#print axioms WeightTurn.eigen_pick
#print axioms WeightTurn.intertwine
#print axioms WeightTurn.axial
