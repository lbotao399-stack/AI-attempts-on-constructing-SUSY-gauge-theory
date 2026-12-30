import CteClaim

/-!
# The Poincaré representation and the remaining data on its canonical domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H} {U : E4 → H ≃ₗᵢ[ℂ] H}

structure Cover (U : E4 → H ≃ₗᵢ[ℂ] H) where
  act : SL2 →* (H ≃ₗᵢ[ℂ] H)
  continuous (v : H) : Continuous fun A => act A v
  covariant (A : SL2) (x : E4) (v : H) : act A (U x v) = U (GoT.lorentz A x) (act A v)

def representation (u : OsReflection.Translations P U) (a : Cover U) :
    PoincareRep H where
  trans := U
  trans_add := u.trans_add
  trans_continuous := u.trans_continuous
  lor := a.act
  lor_continuous := a.continuous
  covariant := a.covariant

/-- The remaining raw GoT data on the canonical smooth domain.
No property of these labels, fields or charges is built into this structure. -/
structure Data (V : PoincareRep H) where
  L : Type
  [group : AddCommGroup L]
  [module : Module ℂ L]
  dim : ℕ → Submodule ℂ L
  field : L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ V.smooth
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

def theory {V : PoincareRep H} (Ω : V.smooth) (d : Data V) : Theory where
  H := H
  U := V
  Ω := Ω
  L := d.L
  group := d.group
  module := d.module
  dim := d.dim
  field := d.field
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

#print axioms CommonTime.Cover
#print axioms CommonTime.representation
#print axioms CommonTime.Data
#print axioms CommonTime.theory
end CommonTime
