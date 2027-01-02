import TargetThinPolynomials.Atoms

/-! Every bare polynomial has a finite word degree and coefficient budget independent of grid and base point. No gauge invariance or choice of representatives of link orbits is needed. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetReconstruction BareReading
theorem fixed_bare (v : Bare) :
    ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (k : ℕ+) (x : Lattice k),
      costs q B (fun U => bareField x U v) := by
  refine Algebra.adjoin_induction (R := ℂ) (s := letters)
    (p := fun f _ => ∃ (q : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ (k : ℕ+) (x : Lattice k),
      costs q B (fun U => seenGluinos x (f (seenLinks x U)))) ?_ ?_ ?_ ?_ v.property
  · rintro f (⟨e,rfl⟩|⟨j,rfl⟩)
    · refine ⟨0,1,zero_le_one,fun k x => ?_⟩
      simp only [AlgHom.commutes]
      exact costs.scalar (fun U => (seenLinks x U e.1).val e.2.1 e.2.2)
        (fun _ => link_le _ _ _)
    · exact ⟨1,1,zero_le_one,fun _ x => costs.generator x j⟩
  · intro z
    refine ⟨0,‖z‖,norm_nonneg _,fun k x => ?_⟩
    change costs 0 ‖z‖ (fun _ => seenGluinos x (algebraMap ℂ Gluinos z))
    simp only [AlgHom.commutes]
    exact costs.scalar (fun _ => z) (fun _ => le_rfl)
  · rintro a b _ _ ⟨j,U,hu,h⟩ ⟨l,V,hv,g⟩
    refine ⟨max j l,U+V,add_nonneg hu hv,fun k x => ?_⟩
    simp only [Pi.add_apply,map_add]
    exact (h k x).add (g k x)
  · rintro a b _ _ ⟨j,U,hu,h⟩ ⟨l,V,hv,g⟩
    refine ⟨j+l,U*V,mul_nonneg hu hv,fun k x => ?_⟩
    simp only [Pi.mul_apply,map_mul]
    exact (h k x).mul (g k x)

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.fixed_bare
