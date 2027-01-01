import ColumnTwist.Orbit
import ColumnTwist.Filtered
import ColumnTwist.Projected

/-! The projected start on the gauge-invariant filtration used by the statement. Colour invariance is supplied in particular by a single covariance for all three diagonal copies. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01
namespace ColumnTwist

variable {C : Factor → Factor → ℂ} {d : ℕ} {V : Raw}

theorem gauge (h : Parity C) (e : Invariant C) (v : V ∈ polyDim d) :
    start C false V ∈ polyDim d := by
  refine ⟨preserves _ v.1,fun u => ?_⟩
  rw [← rotated_start u h e,v.2 u]

variable {Q : Type} [Fintype Q] [DecidableEq Q] (S : Stencil Q)

theorem stencil_parity : Parity (covariance S) := by
  intro p q t
  rw [cross_only S p q t]
  cases kind p <;> rfl

theorem projected_gauge (h : Invariant (covariance S)) (v : V ∈ polyDim d) :
    start (covariance S) false V ∈ polyDim d :=
  gauge (stencil_parity S) h v

theorem projected_copies {B : Letter → Letter → ℂ}
    (e : covariance S = copies B) (v : V ∈ polyDim d) :
    start (covariance S) false V ∈ polyDim d :=
  projected_gauge S (by rw [e]; exact invariant_copies B) v

end ColumnTwist

#print axioms ColumnTwist.gauge
#print axioms ColumnTwist.stencil_parity
#print axioms ColumnTwist.projected_gauge
#print axioms ColumnTwist.projected_copies
