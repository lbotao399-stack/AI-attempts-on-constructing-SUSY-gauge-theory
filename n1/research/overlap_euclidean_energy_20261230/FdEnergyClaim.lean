import FdClaim
import GoT.Compat

/-!
# The generator identity and propagation of the field bound to every energy graph
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

open scoped GoT.LineDeriv

def Commutator (T : Theory) : Prop :=
  ∀ e V (f : Test),
    T.U.gen e * T.field V f - T.field V f * T.U.gen e = -T.field V (∂_{e} f)

def GeneratorClaim : Prop :=
  ∀ {T : Theory}, Bound T → Adjoints T → Translations T → Commutator T

def EnergyClaim : Prop :=
  ∀ {T : Theory}, T.U.SpectrumIn forwardCone → Bound T → Adjoints T → Translations T →
    EnergyBound T

def EnergyOrder (T : Theory) (V : T.L) (N k : ℕ) : Prop :=
  ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖

def OrderClaim : Prop :=
  ∀ {T : Theory}, T.U.SpectrumIn forwardCone → Commutator T →
    ∀ V N, EnergyOrder T V N 0 → ∀ k, EnergyOrder T V N k

#print axioms FieldReconstruction.Commutator
#print axioms FieldReconstruction.GeneratorClaim
#print axioms FieldReconstruction.EnergyClaim
#print axioms FieldReconstruction.EnergyOrder
#print axioms FieldReconstruction.OrderClaim
end FieldReconstruction
