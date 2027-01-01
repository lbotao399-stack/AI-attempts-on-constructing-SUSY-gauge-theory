import WilsonCompare.Comparison
import WilsonCompare.Admitted
import IndexTransport.Identity

/-! The physical integer index and its four-divisibility test after a comparison. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1WilsonGapAlgebraU01 (WilsonFrame Switch)
open IndexTransport
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1MatrixSpectralU01
namespace WilsonCompare

open XuGap (ActualU1FiniteRegulator)
open XuGap.OriginalMeasure

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (a : gaugeDensity r.beta U ≠ 0) {z : Fin 4 → ℂ} (p : Circular z)
    (V : WilsonFrame J) (b : Tight V)
    (M : Matrix J r.slots ℂ) (src : Mᴴ * M = 1) (dst : M * Mᴴ = 1)
    (g : ∀ i, V.gamma i * M = M * (rotate U p).gamma i)
    (c : V.chir * M = M * (rotate U p).chir)
    (d : ∑ i, ‖V.T i * M - M * changed U z i‖ ≤ 1/2)

include a b p src dst g c d

theorem physical :
    signIndex V.H = (indexValue r U:ℂ) :=
  (transfer_shifts M src dst (seam r.beta U a p) b g c d).trans (on_support r U a p)

theorem divided :
    (4:ℤ) ∣ indexValue r U ↔ ∃ k : ℤ, signIndex V.H = 4*(k:ℂ) := by
  rw [physical r U a p V b M src dst g c d]
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,by exact_mod_cast e⟩
  · rintro ⟨k,e⟩
    exact ⟨k,by exact_mod_cast e⟩

end WilsonCompare

#print axioms WilsonCompare.physical
#print axioms WilsonCompare.divided
