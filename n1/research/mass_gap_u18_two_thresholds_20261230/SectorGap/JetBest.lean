import SectorGap.JetProjection

/-!
# A simultaneous choice of representatives

A single linear map works at every weight, with no choice of axes
in its characterization. It fixes every grouped polynomial, even
when no one permutation orders the whole polynomial.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Jets

def level (k : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, wordWeight l = k ∧ P = word l}

theorem word_level (l : List Factor) : word l ∈ level (wordWeight l) :=
  Submodule.subset_span ⟨l,rfl,rfl⟩

theorem slice_le (k : ℕ) : slice k ≤ level k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,rfl,_,rfl⟩
  exact word_level l

def best : Raw →ₗ[ℂ] Raw := Wick.onLists fun l => (nearest_word l).choose

theorem best_word (l : List Factor) : Nearest (wordWeight l) (word l) (best (word l)) := by
  have a : best (word l) = (nearest_word l).choose :=
    Wick.on_letters (fun u => (nearest_word u).choose) l
  rw [a]
  exact (nearest_word l).choose_spec

theorem best_level {k : ℕ} {P : Raw} (h : P ∈ level k) : Nearest k P (best P) := by
  unfold level at h
  induction h using Submodule.span_induction with
  | mem Q e => obtain ⟨l,rfl,rfl⟩ := e; exact best_word l
  | zero => rw [map_zero]; exact nearest_self (zero_mem _)
  | add P Q _ _ a b =>
    rw [map_add]
    refine ⟨add_mem a.inside b.inside,?_,fun Z t => ?_⟩
    · rw [add_sub_add_comm]
      exact add_mem a.same b.same
    rw [add_sub_add_comm,map_add pairing,LinearMap.add_apply,a.perp _ t,b.perp _ t,add_zero]
  | smul c P _ a =>
    rw [map_smul]
    refine ⟨Submodule.smul_mem _ _ a.inside,?_,fun Z t => ?_⟩
    · rw [← smul_sub]
      exact Submodule.smul_mem _ _ a.same
    rw [← smul_sub,map_smulₛₗ,LinearMap.smul_apply,a.perp _ t,smul_zero]

theorem best_fixed {P : Raw} (h : P ∈ Wick.groupedSpace) : best P = P := by
  unfold Wick.groupedSpace at h
  induction h using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨l,s,rfl⟩ := e
    exact (best_word l).unique (nearest_self (Submodule.subset_span ⟨l,rfl,s,rfl⟩))
  | zero => exact map_zero _
  | add P Q _ _ a b => rw [map_add,a,b]
  | smul c P _ a => rw [map_smul,a]

theorem best_class (P : Raw) : classicalZero.mkQ (best P) = classicalZero.mkQ P := by
  induction mem_word P using Submodule.span_induction with
  | mem Q e =>
    obtain ⟨l,rfl⟩ := e
    exact ((Submodule.Quotient.eq classicalZero).mpr (best_word l).same).symm
  | zero => rw [map_zero]
  | add P Q _ _ a b => rw [map_add,map_add,a,b,map_add]
  | smul c P _ a => rw [map_smul,map_smul,a,map_smul]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.best_word
#print axioms SectorGap.LocalOrder.Jets.best_level
#print axioms SectorGap.LocalOrder.Jets.best_fixed
#print axioms SectorGap.LocalOrder.Jets.best_class
