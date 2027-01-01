import LatticeSymm.Detect

/-! The two columns remain independent after passage to the original
free equations. A plane avoiding the observed axis kills only T.
A plane containing that axis then detects T. -/

noncomputable section

open scoped BigOperators
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 LatticeDag LatticeDag.Symmetry
open LatticeDag.OneMap Recon.Quarter

open GoT GoT.Theory LatticeDag.FieldNodes
open scoped Matrix

namespace LatticeSymm


theorem T_off {a b ν : Fin 4} (ha : ν ≠ a) (hb : ν ≠ b) (i : Fin 4) :
    observe a b (currentT ν i) = 0 := by
  simp [observed_T, delta, ha, hb]

theorem T_on {ν b : Fin 4} (h : ν ≠ b) (i : Fin 4) :
    observe ν b (currentT ν i) ≠ 0 := by
  rw [observed_T]
  simp only [delta, ite_true, if_neg h, one_smul, zero_smul, sub_zero]
  exact smul_ne_zero (by norm_num) (act_basis_ne (gamma_square b) i)

theorem current_free (s t : ℂ) (μ : Fin 4) (i : Fin 2) :
    current s t μ i ∈ freeNull ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    obtain ⟨a, b, hab, ha, hb⟩ :=
      (show ∀ ν : Fin 4, ∃ a b, a ≠ b ∧ ν ≠ a ∧ ν ≠ b by decide) (μ - 1)
    have e := observed_zero h a b
    rw [current, map_add, map_smul, map_smul, T_off ha hb, smul_zero, add_zero] at e
    have hs := (smul_eq_zero.mp e).resolve_right (S_nonzero hab _ _)
    have f := observed_zero h (μ - 1) b
    rw [current, hs, zero_smul, zero_add, map_smul] at f
    exact ⟨hs, (smul_eq_zero.mp f).resolve_right (T_on hb _)⟩
  · rintro ⟨rfl, rfl⟩
    simp [current]

theorem current_unique (s t s' t' : ℂ) (μ : Fin 4) (i : Fin 2) :
    current s t μ i - current s' t' μ i ∈ freeNull ↔ s = s' ∧ t = t' := by
  rw [← sub_eq_zero (a := s) (b := s'), ← sub_eq_zero (a := t) (b := t'), ← current_free _ _ μ i]
  simp only [current, sub_smul]
  rw [add_sub_add_comm]

end LatticeSymm

#print axioms LatticeSymm.T_off
#print axioms LatticeSymm.T_on
#print axioms LatticeSymm.current_free
#print axioms LatticeSymm.current_unique
