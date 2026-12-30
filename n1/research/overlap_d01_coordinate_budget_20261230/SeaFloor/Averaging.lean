import SeaFloor.WeylBasis

/-! Integrate any finite collection without changing the density or moving the maximizing coordinate inside the integral. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def readRow (s : ActualU1ResidualStage) (j : Slot s.reference.geometry.n) : Family s :=
  fun _ => unitRow j

theorem read_control (j : Slot s.reference.geometry.n) : Controlled s (readRow s j) 1 :=
  ⟨measurable_const,fun _ _ => (unit_norm j).le⟩

theorem read_chiral (j : Slot s.reference.geometry.n) :
    Chiral s (readRow s j) (signSpin j.2.1) :=
  fun _ _ => unit_weyl j

include hs in
theorem integrate_prices {ι : Type} [Fintype ι] (f : ι → Family s) (hf : ∀ i, Continuous (f i))
    {r : ℝ} (b : ∀ U, Active s.reference.beta U s.mass →
      r ≤ ∑ i, power U s.mass (f i U)) :
    r ≤ ∑ i, budget s (f i) := by
  let p (i : ι) (U : Field s) := sea s U * power U s.mass (f i U)
  have hp (i : ι) : Integrable (p i) (links s) := power_integrable hs (hf i)
  change r ≤ ∑ i, (∫ U, p i U ∂links s) / s.Z.re
  rw [← Finset.sum_div,← integral_finset_sum (f:=p) Finset.univ (fun i _ => hp i)]
  apply (le_div_iff₀ (stage_positive s hs)).mpr
  rw [← sea_total,← integral_const_mul]
  apply integral_mono ((sea_integrable s).const_mul _) (integrable_finset_sum _ (fun i _ => hp i))
  intro U
  simp only [p,← Finset.mul_sum]
  by_cases e : sea s U = 0
  · simp [e]
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (b U (sea_active s hs e)) (sea_nonneg s hs U)

#print axioms XuGap.SeaFloor.readRow
#print axioms XuGap.SeaFloor.read_control
#print axioms XuGap.SeaFloor.read_chiral
#print axioms XuGap.SeaFloor.integrate_prices

end XuGap.SeaFloor
