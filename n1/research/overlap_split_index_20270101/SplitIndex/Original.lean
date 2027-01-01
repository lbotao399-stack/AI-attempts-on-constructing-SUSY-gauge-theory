import SplitIndex.Trisect
import WilsonCompare.Physical

/-! Changing dimension at the original physical regulator and arbitrary circular seam phases. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (a : gaugeDensity r.beta U ≠ 0) {z : Fin 4 → ℂ} (p : Circular z) (μ : Fin 4)

include a in
theorem original_child {P : Type} [Fintype P] [DecidableEq P] (k : P) (π : Equiv.Perm P) :
    signIndex (child (rotate U p) μ k π).H = (indexValue r U : ℂ) :=
  (child_index _ _ _ _ (seam r.beta U a p)).trans (on_support r U a p)

include a in
theorem original_three {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (V : WilsonFrame J) (M : Matrix J (Fin 3 × r.slots) ℂ)
    (b : Tight V) (src : Mᴴ * M = 1) (dst : M * Mᴴ = 1)
    (g : ∀ i, V.gamma i * M = M * diag (fun _ => (rotate U p).gamma i))
    (c : V.chir * M = M * diag (fun _ => (rotate U p).chir))
    (l : V.T μ * M = M * along (rotate U p) μ)
    (d : ∀ i, i ≠ μ → ‖V.T i * M - M * diag (fun _ => changed U z i)‖ ≤ 1/6) :
    signIndex V.H = (indexValue r U : ℂ) :=
  (trisect _ μ V M (seam r.beta U a p) b src dst g c l d).trans (on_support r U a p)

end SplitIndex

#print axioms SplitIndex.original_child
#print axioms SplitIndex.original_three
