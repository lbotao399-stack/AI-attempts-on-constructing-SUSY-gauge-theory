import SectorGap.QuarticTurn

/-! # Range, nilpotence and inverse of the six-pair correction -/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace SectorGap.LocalOrder.Quartic

theorem two_weight (p q : Index) : wordWeight [factor p,factor q] = 6 := by
  simp [wordWeight,factor,Letter.weight]

theorem two_mem (p q : Index) : two p q ∈ rawDim 6 :=
  Submodule.subset_span ⟨_,by simp, (two_weight p q).le,rfl⟩

theorem mix_mem (p q r s : Index) : mix p q r s ∈ rawDim 6 := by
  unfold mix
  repeat' first | apply add_mem | apply sub_mem | apply Submodule.smul_mem | apply two_mem

theorem term_eq (v : Four) : term (letters v) = mix v.1 v.2.1 v.2.2.1 v.2.2.2 := rfl

theorem range_raw (P : Raw) : trace P ∈ rawDim 6 := by
  rw [finite]
  refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
  rw [term_eq]
  exact mix_mem _ _ _ _

theorem range_poly {k : ℕ} {P : Raw} (h : P ∈ polyDim k) : trace P ∈ polyDim 6 := by
  exact ⟨range_raw P,fun u => by rw [← equivariant,h.2 u]⟩

theorem nilpotent (P : Raw) : trace (trace P) = 0 :=
  small (by decide) (range_raw P)

theorem two_coeff (l : List Factor) (h : wordWeight l ≠ 6) (p q : Index) :
    coeffL l (two p q) = 0 := by
  change coeff l (LatticeGap.word _) = 0
  rw [coeff_word,if_neg]
  rintro rfl
  exact h (two_weight p q)

theorem term_coeff (l : List Factor) (h : wordWeight l ≠ 6) (v : Four) :
    coeffL l (term (letters v)) = 0 := by
  simp only [term_eq,mix,map_add,map_sub,map_smul,two_coeff l h,smul_zero,
    add_zero,sub_zero]

theorem range_coeff (l : List Factor) (h : wordWeight l ≠ 6) (P : Raw) :
    coeffL l (trace P) = 0 := by
  rw [finite]
  simp only [map_sum,map_smul,term_coeff l h,smul_zero,Finset.sum_const_zero]

def adjust (z : ℂ) : Raw →ₗ[ℂ] Raw := LinearMap.id + z • trace

theorem adjust_apply (z : ℂ) (P : Raw) : adjust z P = P + z • trace P := rfl

theorem below (z : ℂ) {k : ℕ} (hk : k < 12) {P : Raw} (h : P ∈ polyDim k) :
    adjust z P = P := by
  rw [adjust_apply,small hk h.1,smul_zero,add_zero]

theorem preserves (z : ℂ) {k : ℕ} {P : Raw} (h : P ∈ polyDim k) :
    adjust z P ∈ polyDim k := by
  by_cases hk : k < 12
  · rw [below z hk h]
    exact h
  exact add_mem h (Submodule.smul_mem _ z (polyDim_mono (by omega : 6 ≤ k) (range_poly h)))

theorem undo (z : ℂ) (P : Raw) : adjust (-z) (adjust z P) = P := by
  simp [adjust_apply,map_add,map_smul,nilpotent]

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.two_weight
#print axioms SectorGap.LocalOrder.Quartic.two_mem
#print axioms SectorGap.LocalOrder.Quartic.mix_mem
#print axioms SectorGap.LocalOrder.Quartic.term_eq
#print axioms SectorGap.LocalOrder.Quartic.range_raw
#print axioms SectorGap.LocalOrder.Quartic.range_poly
#print axioms SectorGap.LocalOrder.Quartic.nilpotent
#print axioms SectorGap.LocalOrder.Quartic.two_coeff
#print axioms SectorGap.LocalOrder.Quartic.term_coeff
#print axioms SectorGap.LocalOrder.Quartic.range_coeff
#print axioms SectorGap.LocalOrder.Quartic.adjust_apply
#print axioms SectorGap.LocalOrder.Quartic.below
#print axioms SectorGap.LocalOrder.Quartic.preserves
#print axioms SectorGap.LocalOrder.Quartic.undo
