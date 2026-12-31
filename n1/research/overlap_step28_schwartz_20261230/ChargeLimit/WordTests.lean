import ChargeLimit.WordEndpoint
import ChargeLimit.CarrierTests

/-! Assembly from the scalar Euclidean word input. The flow,
vacuum vector and rows in the remaining tests are those constructed
from the Gram data and the compact insertion matrices. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

open Physical Ordered Reconstruction Coordinates

structure WordInput (D : Type) [AddCommGroup D] [Module ℂ D] where
  G : Entries D
  S : ℝ → Three → D → D
  law : EuclideanWords G S
  empty : D
  vacuum : VacuumPair G S empty
  insertions : Insertions (wordNorm G) S
  adjoint : Reversal insertions

namespace WordInput
variable (P : WordInput D)

def carrier := P.law.gram.carrier

def evolution : Evolution P.carrier P.S := P.law.evolution

def endpoint : UnitEnd P.evolution.flow := P.evolution.endpoint P.vacuum

def rows : Rows P.evolution.flow := P.evolution.model.rows P.insertions

theorem reflected : Reflected P.rows :=
  (P.evolution.model.reflected_iff _).mpr P.adjoint

end WordInput

structure GramChecks (L : Regulators) (P : WordInput D) (B : TestFamily) (z y w : ℂ) : Prop where
  canonical : shrink L = L
  products : ChosenProducts L P.rows P.endpoint.ends
  charts : Charts P.rows P.endpoint
  ward : WardLimits P.rows P.endpoint B z y w
  short : Free.LatticeShort L

namespace GramChecks
variable {L : Regulators} {P : WordInput D} {B : TestFamily} {z y w : ℂ}

theorem checks (h : GramChecks L P B z y w) : CarrierChecks L P.rows P.endpoint B z y w :=
  ⟨h.canonical,h.products,P.reflected,h.charts,h.ward,h.short⟩

theorem charged (h : GramChecks L P B z y w) : ChargedLaw L z y w Interacting :=
  h.checks.charged

theorem construct (h : GramChecks L P B z y w) : Paper.SuperYangMills :=
  h.checks.construct

end GramChecks
end ChargeLimit.Heat
