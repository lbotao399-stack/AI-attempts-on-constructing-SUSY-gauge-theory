import SelectedSector.AxialFlux

/-! Two separate vacuum differences. The finite plaquette calculation fixes the sign and coefficient of the trace comparison before passing to a limit. -/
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

theorem plaquette_limit (lim : LimitsAt S x i c H r e) :
    Tendsto (fun n => plaquetteGap (fam.tr x) i (c n)) atTop
      (𝓝 (r * (4*(Real.pi^2/3)*(fam.tr x).side i^4*e))) := by
  apply (lim.ratio.mul (lim.energy.const_mul (4*(Real.pi^2/3)*(fam.tr x).side i^4))).congr
  exact fun n => (bare_difference fam x i (c n)).symm

def traceComparison (D : Notes (fam.tr x)) (θ : Label) (i : ℕ) (c : ℕ → ℕ) : Prop :=
  Tendsto (fun n => plaquetteGap (fam.tr x) i (c n) -
    (Real.pi^2/3)*traceGap D θ i (c n)) atTop (𝓝 0)

theorem trace_limit (lim : LimitsAt S x i c H r e) (compare : traceComparison D θ i c) :
    Tendsto (fun n => traceGap D θ i (c n)) atTop
      (𝓝 (4*(fam.tr x).side i^4*r*e)) := by
  have hr : Real.pi^2/3 ≠ 0 := by positivity
  have g := ((plaquette_limit lim).sub compare).div_const (Real.pi^2/3)
  have h : (r * (4*(Real.pi^2/3)*(fam.tr x).side i^4*e) - 0) / (Real.pi^2/3) =
      4*(fam.tr x).side i^4*r*e := by field_simp; ring
  rw [h] at g
  refine g.congr fun n => ?_
  rw [sub_sub_cancel,mul_div_cancel_left₀ _ hr]

theorem flux_limit {q : FluxTest} (lim : LimitsAt S x i c H r e)
    (ord : Tendsto (fun n => readFluxA U q i (c n)) atTop (𝓝 m))
    (per : Tendsto (fun n => readFluxP U q i (c n)) atTop (𝓝 0)) :
    Tendsto (fun n => fluxGap U q i (c n)) atTop (𝓝 (-r*m)) := by
  have h := lim.ratio.mul (per.sub ord)
  rw [zero_sub,mul_neg,←neg_mul] at h
  exact h

#print axioms XuGap.SelectedSector.plaquette_limit
#print axioms XuGap.SelectedSector.traceComparison
#print axioms XuGap.SelectedSector.trace_limit
#print axioms XuGap.SelectedSector.flux_limit
end XuGap.SelectedSector
