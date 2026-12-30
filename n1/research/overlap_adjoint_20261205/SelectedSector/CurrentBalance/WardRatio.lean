import SelectedSector.TraceLimit

/-! Comparison is made before division by the magnetic ratio. It suffices to test arbitrarily fine local profiles and then arbitrarily late cutoffs. A single diagonal sequence is insufficient. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

open GoT LatticeGap.Xi LatticeDag.BoundsSplit
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

variable {D : Notes (fam.tr x)} {U : Fin 4 → TimeCurrent D} {θ : Label}
    {a m : ℝ} {Q : ℕ → FluxTest}

def wardResidual (D : Notes (fam.tr x)) (U : Fin 4 → TimeCurrent D)
    (Q : ℕ → FluxTest) (θ : Label) (i : ℕ) (c : ℕ → ℕ) (a : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ᶠ q in atTop, ∃ᶠ n in atTop,
    |4*(fam.tr x).side i^4 * fluxGap U (Q q) i (c n) - a * traceGap D θ i (c n)| ≤ ε

theorem ward_ratio (lim : LimitsAt S x i c H r e) (compare : traceComparison D θ i c)
    {M : ℕ → ℝ}
    (ord : ∀ q, Tendsto (fun n => readFluxA U (Q q) i (c n)) atTop (𝓝 (M q)))
    (per : ∀ q, Tendsto (fun n => readFluxP U (Q q) i (c n)) atTop (𝓝 0))
    (localized : Tendsto M atTop (𝓝 m)) (error : wardResidual D U Q θ i c a) :
    m = -(a*e) := by
  let V := (fam.tr x).side i^4
  have t := (trace_limit lim compare).const_mul a
  have h (q) := ((flux_limit lim (ord q) (per q)).const_mul (4*V)).sub t
  have bound : |4*V * (-r*m) - a*(4*V*r*e)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have L := (((localized.const_mul (-r)).const_mul (4*V)).sub_const (a*(4*V*r*e))).abs
    exact le_of_tendsto_of_frequently L ((error ε hε).mono fun q hq =>
      le_of_tendsto_of_frequently (h q).abs hq)
  have hv : 0 < V := pow_pos (side_pos _ _) _
  have hr := lim.pos
  have z := abs_nonpos_iff.mp bound
  apply mul_left_cancel₀ (show 4*V*r ≠ 0 by positivity)
  linarith only [z]

#print axioms XuGap.SelectedSector.wardResidual
#print axioms XuGap.SelectedSector.ward_ratio
end XuGap.SelectedSector
