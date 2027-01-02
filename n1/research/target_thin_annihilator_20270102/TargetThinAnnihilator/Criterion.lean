import TargetThinAnnihilator.Cut

/-! Exact annihilator at one Wilson-supported field. All ordinary spectators outside the ball are allowed, with no hypothesis on the numerical massless inverse. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
variable {t : ℕ} {x : Lattice N} {U : Links N}
theorem equation_dual (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (W : Grassmann N) :
    (∀ Y ∈ equationSpace t x U, pair (charge N * dirac U) W Y = 0) ↔ outside t x W := by
  constructor
  · intro h
    apply cuts.mpr
    intro i hi
    apply distinguish (B := charge N * dirac U) charge_transpose field_square (physical_aux_ne N)
    intro P
    have hy := h (foldAux (charge N) (corrected (charge N) (dirac U) i P))
      (Submodule.subset_span (show ∃ (j : Component N) (Q : Rows (Component N)),
          distance j.1 x ≤ t ∧ foldAux (charge N) (corrected (charge N) (dirac U) i P) =
            foldAux (charge N) (corrected (charge N) (dirac U) j Q) from ⟨i,P,hi,rfl⟩))
    rw [pair_apply, separate charge_transpose field_square (support_skew hc U hu)] at hy
    exact (mul_eq_zero.mp hy).resolve_left Complex.I_ne_zero
  · intro h Y hY
    have he := in_equation (t := t) (x := x) (L := 1) (R := W) hc hu
      (fun i hi => ⟨absent_one i, h i hi⟩) hY
    rw [pair_apply]
    have hslot : slot (charge N * dirac U) 1 W Y =
        berezinOn (gaussianOn (charge N * dirac U) * (Y * W)) := by
      simp only [slot, LinearMap.coe_mk, AddHom.coe_mk, one_mul]
    exact hslot.symm.trans he

theorem equation_iff (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    (A : Grassmann N) :
    A ∈ equationSpace t x U ↔
    ∀ W, outside t x W → berezinOn (gaussianOn (charge N * dirac U) * (A * W)) = 0 := by
  rw [in_span (charge N * dirac U) _ A]
  apply forall_congr'
  intro W
  rw [equation_dual hc hu, pair_apply]

theorem obstruction (hc : IsCutoff c) (hu : wilsonWeight β c U ≠ 0)
    {A : Grassmann N} (h : A ∉ equationSpace t x U) :
    ∃ W, outside t x W ∧ berezinOn (gaussianOn (charge N * dirac U) * (A * W)) ≠ 0 := by
  rw [equation_iff hc hu] at h
  push Not at h
  exact h

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.equation_dual
#print axioms TargetThinAnnihilator.equation_iff
#print axioms TargetThinAnnihilator.obstruction
