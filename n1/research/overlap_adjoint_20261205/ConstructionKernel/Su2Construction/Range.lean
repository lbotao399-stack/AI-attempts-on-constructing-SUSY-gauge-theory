import Su2Construction.Definitions

/-! Lattice balls use signed nearest-neighbor paths on the actual torus.
An edge is named by the origin of its stored positive link, including when
the path takes a backward step. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

def reachable (d : ℕ) (x y : Site n) : Prop :=
  ∃ p : List Step, p.length ≤ d ∧ p.foldl move x = y

def agreeAt (d : ℕ) (x : Site n) (U V : Config n) : Prop :=
  ∀ y, reachable d x y → ∀ μ, U (y,μ) = V (y,μ)

structure LocalRows (d : ℕ) (A : Config n → Op n) : Prop where
  range (U : Config n) (i j : Slot n) : ¬ reachable d i.1 j.1 → A U i j = 0
  equal (U V : Config n) (i j : Slot n) : agreeAt d i.1 U V → A U i j = A V i j

def partialOverlap (L : ℕ) (U : Config n) : Op n :=
  (1/2:ℂ) • (1 + chir * (((1/16:ℂ) • wilsonH U) * ∑ j ∈ Finset.range L,
    (signCoeff j : ℂ) • (slack (wilsonH U))^j))

end XuGap.Su2Construction
end
