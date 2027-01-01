import WeightTurn.Spectrum
import WeightTurn.Finite

/-! A finite spectral elimination on each individual polynomial proves that every dilation-invariant relation splits, with no choice of degree bound on the relation space. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

theorem isolate (M : Submodule ℂ Raw) (s : ∀ P ∈ M, D P ∈ M) (m : ℕ)
    {P : Raw} (p : P ∈ M) : piece m P ∈ M := by
  obtain ⟨t,h⟩ := finite_weights P
  have hh : ∀ l, wordWeight l ≠ m → wordWeight l ∉ t → coeffL l P = 0 :=
    fun l _ => h l
  clear h
  induction t using Finset.induction_on generalizing P with
  | empty =>
    have e : piece m P = P := by
      apply ext_coeff
      intro l
      rw [pick]
      split
      · rfl
      · next b => exact (hh _ b (by simp)).symm
    exact e.symm ▸ p
  | @insert n t hn ih =>
    by_cases eq : m = n
    · subst n
      exact ih p fun l a b => hh l a (by simp [a,b])
    have r := ih (M.sub_mem (s P p) (M.smul_mem ((2:ℂ)^n) p)) (by
      intro l a b
      rw [map_sub,map_smul,coefficient,smul_eq_mul]
      by_cases e : wordWeight l = n
      · rw [e,sub_self]
      · rw [hh l a (by simp [e,b]),mul_zero,mul_zero,sub_self])
    rw [map_sub,map_smul,sample,← sub_smul] at r
    have nz : (2:ℂ)^m - 2^n ≠ 0 := sub_ne_zero.mpr (fun e => eq (distinct e))
    have w := M.smul_mem ((2:ℂ)^m - 2^n)⁻¹ r
    rwa [inv_smul_smul₀ nz] at w

theorem relation {P : Raw} (h : P ∈ classicalZero) (m : ℕ) :
    piece m P ∈ classicalZero := by
  apply isolate classicalZero _ _ h
  intro Q q
  simpa only [D,Complex.ofReal_ofNat] using dilation_zero 2 q

end WeightTurn

#print axioms WeightTurn.isolate
#print axioms WeightTurn.relation
