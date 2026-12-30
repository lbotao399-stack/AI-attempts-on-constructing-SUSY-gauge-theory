import CteBuildClaim
import FdBasicClaim

/-!
# Separate the raw label and charge data from the field being reconstructed
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal
open OsReflection CommonTime FieldReconstruction WordEstimate CommonReconstruction
namespace CommonFields
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {V : PoincareRep H}

/-- Raw GoT labels and charge data. No smeared operator field is supplied. -/
structure Labels (V : PoincareRep H) where
  L : Type
  [group : AddCommGroup L]
  [module : Module ℂ L]
  dim : ℕ → Submodule ℂ L
  der : Fin 4 → Module.End ℂ L
  star : L →ₛₗ[starRingEnd ℂ] L
  rot : SL2 × SL2 →* Module.End ℂ L
  δ : Fin 2 → Module.End ℂ L
  δb : Fin 2 → Module.End ℂ L
  Q : Fin 2 → Module.End ℂ V.smooth
  Qb : Fin 2 → Module.End ℂ V.smooth
  a : ℝ
  r : ℂ
  rb : ℂ
  φ : L
  φb : L
  R : Fin 4 → L
  J : Fin 4 → Fin 2 → L
  Jb : Fin 4 → Fin 2 → L
  Θ : Fin 4 → Fin 4 → L

def supply (d : Labels V) (F :
    letI := d.group
    letI := d.module
    d.L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ V.smooth) : Data V where
  L := d.L
  group := d.group
  module := d.module
  dim := d.dim
  field := F
  der := d.der
  star := d.star
  rot := d.rot
  δ := d.δ
  δb := d.δb
  Q := d.Q
  Qb := d.Qb
  a := d.a
  r := d.r
  rb := d.rb
  φ := d.φ
  φb := d.φb
  R := d.R
  J := d.J
  Jb := d.Jb
  Θ := d.Θ

/-- This record fixes the type of the kernel. Its zero field has no assumed laws.
Every field used in the conclusion is constructed from the kernel. -/
def carrier (Ω : V.smooth) (d : Labels V) : Theory :=
  letI := d.group
  letI := d.module
  theory Ω (supply d 0)

#print axioms CommonFields.Labels
#print axioms CommonFields.supply
#print axioms CommonFields.carrier
end CommonFields
