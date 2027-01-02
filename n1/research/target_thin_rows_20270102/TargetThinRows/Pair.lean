import TargetThinRows.Tower
import TargetThinRows.Correction

/-! Inputs for one pair of original readings at one grid. Bare coefficients are tested separately. The deleted and mixed budgets may have different exponents. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ}

structure Costs where
  b : ℝ
  C : ℝ
  P : ℝ
  d : ℝ
  D : ℝ
  Q : ℝ
  r : ℝ
  H : ℝ
  drop : 0 < d
  sep : 0 < r
  bound : 0 ≤ H

namespace Tower
variable (S : Tower E ν)

def priced (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (m n : ℕ) (T : Experiment X.R E) (a : Costs) : Prop :=
  S.mesh = (N m n : ℝ) / p m ∧ S.g.w-3 ≤ a.b ∧ S.g.schedule.envelope 0 ≤ a.H ∧
  ∃ (F : Emission (S.space (S.last+1)) (N m n)) (δ : E → ℂ),
    Registered (m := m) (n := n) S.chain T F δ ∧
    Deleted c (β m n) (fun j => F.emit (S.rows j))
      (insertion X m n T.spectator) S.mesh a.C a.P a.d ∧
    ∀ j, let x := S.chain.error (S.last+1) (S.rows j)
         Lower S.g.schedule c (β m n) F (insertion X m n T.spectator) x a.D a.Q a.r a.H ∧
         Lower S.g.schedule c (β m n) F 1 x a.D a.Q a.r a.H

end Tower

end
end TargetThinRows

#print axioms TargetThinRows.Costs
#print axioms TargetThinRows.Tower.priced
