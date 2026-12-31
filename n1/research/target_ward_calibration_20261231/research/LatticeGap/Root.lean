import LatticeGap.Nodes

/-!
# The nodes imply the target
-/

noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory
open XuGap.ActualFiniteSU2OverlapU01

namespace LatticeGap

/-- The Berezin integral of the empty word is the Pfaffian. -/
theorem berezin_one {n : ℕ} [NeZero n] (U : Config n) (m : ℝ) : berezin U m 1 = vacuum U m := by
  have h : ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) 1).coeff =
      Finsupp.single (1 : FreeMonoid (Slot n)) (1 : ℂ) := by
    rw [map_one]; rfl
  rw [berezin, LinearMap.comp_apply, LinearMap.comp_apply]
  change (Finsupp.linearCombination ℂ _) ((FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)) 1).coeff = _
  rw [h, Finsupp.linearCombination_single]
  rw [one_smul, ← fieldWord_empty]
  congr 1
  funext j
  exact Fin.elim0 j

theorem integral_empty (g : (Fin 0 → E4) → ℂ) : ∫ x, g x = g 0 := by
  have h : (volume : Measure (Fin 0 → E4)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ]; simp
  rw [integral_unique, measureReal_def, h, ENNReal.toReal_one, one_smul]
  congr 1
  funext j
  exact j.elim0

/-- On a lattice with nonzero vacuum integral the correlation function of no fields is one. -/
theorem corr_zero {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)
    (h : denominator (n := tr.size i N) (tr.β i N) (tr.m i N) ≠ 0)
    (V : Fin 0 → Label) (f : Fin 0 → Test) : R.corr i N V f = 1 := by
  simp only [Renormalization.corr, List.ofFn_zero, List.prod_nil, expect, berezin_one]
  exact div_self h

/-- A property of almost every pure sector of every limit theory. -/
def Programme.AlmostEverySector (P : Programme) (p : Theory → Prop) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T, Decomposes D →
    ∀ᵐ a ∂D.μ, p (D.F a).theory

end LatticeGap
