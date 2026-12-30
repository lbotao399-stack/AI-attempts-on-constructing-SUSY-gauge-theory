import WkTarget
import WkIdentify
import CoreSupply
import SpinConservation

/-!
# Combining the two chiral channels without presupposing the Ward identity
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem ward : Claim := by
  intro T s c o j ρ g η p u b m V h ch z α
  have y := OddLocal.spin_input c (SUSYCone.to_outer s (LocalCore.to_outer c o))
  have k := TraceBalance.conserved s (VacuumBalance.to_core c) y
  have d : OddLocal.Cyclic T := LocalCore.cyclic ⟨o.vacuum_trans,c.field_trans⟩ o.total
  exact ⟨identify s c d (J := fun μ => T.J μ α) (k.1 α) (first s α) (j.1 α)
      p u b m ch z V (T.δ α V) (s.variation α V h).1,
    identify s c d (J := fun μ => T.Jb μ α) (k.2.1 α) (second s α) (j.2 α)
      p u b m ch z V (T.δb α V) (s.variation α V h).2⟩

#print axioms WeakWard.ward
end WeakWard
