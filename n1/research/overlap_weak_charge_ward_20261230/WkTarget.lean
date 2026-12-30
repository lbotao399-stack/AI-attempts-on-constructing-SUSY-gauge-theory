import CoreReduced
import WkClaim

/-!
# Physical inputs and the Ward identity for arbitrary causal plateaux
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

def LocalWard (T : Theory) : Prop :=
  ∀ {ρ : ℝ} {g : Test} {η : ℝ → ℂ}, Plateau ρ g η →
    ContDiff ℝ ∞ η → HasCompactSupport η → (∫ t, η t) = 1 →
    ∀ V (h : Test), HasCompactSupport h → InDiamond ρ h → ∀ α,
      T.field (T.J 0 α) g * T.field V h - T.field (T.par V) h * T.field (T.J 0 α) g =
        T.field (T.δ α V) h ∧
      T.field (T.Jb 0 α) g * T.field V h - T.field (T.par V) h * T.field (T.Jb 0 α) g =
        T.field (T.δb α V) h

def Claim : Prop :=
  ∀ {T : Theory}, Seed T → VacuumBalance.Core T → LocalCore.Outer T → Inputs T → LocalWard T

def Specialize : Prop := ∀ {T : Theory}, LocalWard T → OneWard T

def Reduced : Prop :=
  ∀ {T : Theory}, Seed T → VacuumBalance.Core T → LocalCore.Outer T → Inputs T → SYM T

def Gap : Prop :=
  ∀ {T : Theory}, Seed T → VacuumBalance.Core T → LocalCore.Outer T → Inputs T → GoT.MassGap T

#print axioms WeakWard.LocalWard
#print axioms WeakWard.Claim
#print axioms WeakWard.Specialize
#print axioms WeakWard.Reduced
#print axioms WeakWard.Gap
end WeakWard
