import GoT.Defs
import LatticeGap.Final
import LatticeGap.Nodes
import LatticeGap.Sectors

/-! # Expansion at short distance, from the average to the sectors: the statement

From `LatticeGap/Nodes.lean` (Lean 4.19, on main). There `Operators` asks also for charges and the stress tensor, and `Decomposes` for one vacuum and for energy bounds that are uniform in
the sectors. The proof uses none of these, so they are left out here. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap

namespace GapAverage.Port

attribute [instance] Decomposition.meas

/-- The clauses about operators that the proof uses. -/
structure OperatorLaws (T : Theory) : Prop where
  fields : Fields T
  locality : Locality T
  spectrum : T.U.SpectrumIn forwardCone

/-- The expectation values of the mixture are the averages of those of the sectors, and almost every sector has the operator clauses. -/
structure MixtureLaws {T : Theory} (D : Decomposition T) : Prop where
  average : ∀ l : List (T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) →
    Integrable (fun a => vev (D.F a).theory l) D.μ ∧ ∫ a, vev (D.F a).theory l ∂D.μ = vev T l
  operators : ∀ᵐ a ∂D.μ, OperatorLaws (D.F a).theory

/-- The expansion of the mixture holds in almost every sector, with the same coefficients. -/
def SectorExpansion : Prop :=
  ∀ T : Theory, LabelSpaces T → LabelRotations T → OperatorLaws T →
    ∀ D : Decomposition T, MixtureLaws D → ∀ n m (S : T.ShortDistance n m),
      ∀ᵐ a ∂D.μ, ∃ S' : (D.F a).theory.ShortDistance n m, S'.c = S.c ∧ S'.D = S.D

end GapAverage.Port
