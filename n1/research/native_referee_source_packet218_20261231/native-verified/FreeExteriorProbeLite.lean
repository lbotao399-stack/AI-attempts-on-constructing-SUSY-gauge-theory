import FreePermutationGramLite
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic

/-! Direct Grassmann reconstruction from all coordinate-dual
polarizations. No finite-basis PBW theorem or independent free
symbol converse is needed. -/
noncomputable section
open scoped BigOperators
namespace FreeExteriorProbeLite
open FreePermutationGramLite

abbrev G (d : ℕ) := ExteriorAlgebra ℂ (Fin d → ℂ)

def gen (d : ℕ) (j : Fin d) : Fin d → ℂ := Pi.single j 1

def wedge (d t : ℕ) (a : Fin t → Fin d) : G d :=
  ExteriorAlgebra.ιMulti ℂ t (fun i => gen d (a i))

theorem coordinate_decomp (d : ℕ) (x : Fin d → ℂ) :
    x = ∑ j : Fin d, x j • gen d j := by
  funext i
  simp [gen,Pi.single_apply]

theorem wedge_coordinate_sum (d t : ℕ) (v : Fin t → Fin d → ℂ) :
    ExteriorAlgebra.ιMulti ℂ t v =
      ∑ a : Fin t → Fin d, (∏ i : Fin t, v i (a i)) • wedge d t a := by
  let A := ExteriorAlgebra.ιMulti ℂ t (M := Fin d → ℂ)
  have h : (fun i : Fin t => ∑ j : Fin d, v i j • gen d j) = v := by
    funext i
    exact (coordinate_decomp d (v i)).symm
  calc
    _ = A (fun i => ∑ j, v i j • gen d j) :=
      congrArg (fun u : Fin t → Fin d → ℂ => A u) h.symm
    _ = _ := by
      change A.toMultilinearMap (fun i => ∑ j, v i j • gen d j) = _
      rw [A.toMultilinearMap.map_sum]
      apply Finset.sum_congr rfl
      intro a _
      exact A.toMultilinearMap.map_smul_univ
        (fun i => v i (a i)) (fun i => gen d (a i))

def alternatingCoordinate {d t : ℕ} (v : Fin t → Fin d → ℂ)
    (a : Fin t → Fin d) : ℂ :=
  ∑ π : Equiv.Perm (Fin t), permWeight true π * ∏ i : Fin t, v i (a (π i))

theorem perm_wedge (d t : ℕ) (a : Fin t → Fin d) (π : Equiv.Perm (Fin t)) :
    wedge d t (a ∘ π) = permWeight true π • wedge d t a := by
  unfold wedge permWeight
  simp only [if_true]
  have h : (fun i => gen d ((a ∘ π) i)) = (fun i => gen d (a i)) ∘ π := rfl
  rw [h,(ExteriorAlgebra.ιMulti ℂ t).map_perm]
  rw [Units.smul_def,Int.cast_smul_eq_zsmul]

theorem permWeight_sq {t : ℕ} (π : Equiv.Perm (Fin t)) :
    permWeight true π * permWeight true π = 1 := by
  calc
    _ = permWeight true π * permWeight true π⁻¹ := by rw [permWeight_inv]
    _ = permWeight true (π * π⁻¹) := (permWeight_mul true π π⁻¹).symm
    _ = 1 := by simp [permWeight]

theorem permutation_coordinate_term (d t : ℕ) (v : Fin t → Fin d → ℂ)
    (π : Equiv.Perm (Fin t)) :
    (∑ a : Fin t → Fin d,
      (permWeight true π * ∏ i : Fin t, v i (a (π i))) • wedge d t a) =
      ExteriorAlgebra.ιMulti ℂ t v := by
  let e : (Fin t → Fin d) ≃ (Fin t → Fin d) :=
    { toFun := fun a => a ∘ π
      invFun := fun b => b ∘ π.symm
      left_inv := fun a => by funext i; simp
      right_inv := fun a => by funext i; simp }
  calc
    _ = ∑ b : Fin t → Fin d, (∏ i : Fin t, v i (b i)) • wedge d t b := by
      apply Fintype.sum_equiv e
      intro a
      change (permWeight true π * ∏ i, v i (a (π i))) • wedge d t a =
        (∏ i, v i (a (π i))) • wedge d t (a ∘ π)
      rw [perm_wedge,smul_smul,mul_comm (permWeight true π)]
    _ = _ := (wedge_coordinate_sum d t v).symm

/-- Exact inverse to the odd antisymmetrized coordinate probe:
one factorial, even when states have repeated coordinate labels
and hence zero exterior wedge. -/
theorem odd_probe_inverse (d t : ℕ) (v : Fin t → Fin d → ℂ) :
    (∑ a : Fin t → Fin d, alternatingCoordinate v a • wedge d t a) =
      (t.factorial : ℂ) • ExteriorAlgebra.ιMulti ℂ t v := by
  unfold alternatingCoordinate
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  simp_rw [permutation_coordinate_term]
  simp [Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,Nat.cast_smul_eq_nsmul]

theorem even_probe_inverse (s : ℕ) (v : Fin s → ℂ) :
    (∑ π : Equiv.Perm (Fin s), ∏ i : Fin s, v i) =
      (s.factorial : ℂ) * ∏ i, v i := by
  simp [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

#print axioms FreeExteriorProbeLite.wedge_coordinate_sum
#print axioms FreeExteriorProbeLite.odd_probe_inverse
#print axioms FreeExteriorProbeLite.even_probe_inverse
end FreeExteriorProbeLite
