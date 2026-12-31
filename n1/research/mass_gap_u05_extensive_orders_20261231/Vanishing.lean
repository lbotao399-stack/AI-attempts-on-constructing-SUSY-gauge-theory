import LinkVolume.PathTest
import LinkVolume.Extensive

/-! The integer inequalities in the path test are exactly vanishing density at fixed physical side. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}
variable {f : ℕ → ℕ}

theorem sites_pos (tr : Trajectory) (i N : ℕ) : 0 < sites tr i N :=
  pow_pos (NeZero.pos _) _

theorem sites_grow (tr : Trajectory) (i : ℕ) (k : ℕ) :
    ∀ᶠ N in atTop, k < sites tr i N := by
  have a := side_strict tr i
  filter_upwards [(scale_large tr).eventually (eventually_gt_atTop ((k:ℝ)/tr.side i))]
    with N h
  have q : (k:ℝ) < tr.size i N := by
    rw [size_factor,mul_comm]
    exact (div_lt_iff₀ a).mp h
  exact lt_of_lt_of_le (by exact_mod_cast q : k < tr.size i N)
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)

def Vanishing (tr : Trajectory) (i : ℕ) (f : ℕ → ℕ) : Prop :=
  Tendsto (fun N => (f N:ℝ)/sites tr i N) atTop (𝓝 0)

theorem thin_iff : Thin f (sites tr i) ↔ Vanishing tr i f := by
  have p (N : ℕ) : 0 < (sites tr i N:ℝ) := Nat.cast_pos.mpr (sites_pos _ _ _)
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε e
    obtain ⟨m,q⟩ := exists_nat_gt (1/ε)
    have a : 0 < (m:ℝ) := (by positivity : (0:ℝ) < 1/ε).trans q
    have b : 1/(m:ℝ) < ε := (div_lt_iff₀ a).mpr (by linarith [(div_lt_iff₀ e).mp q])
    filter_upwards [h m] with N r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    apply lt_trans _ b
    apply (div_lt_div_iff₀ (p N) a).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast r
  intro h m
  have e : (0:ℝ) < 1/((m:ℝ)+1) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds e)] with N a
  have q := (div_lt_div_iff₀ (p N) (by positivity : (0:ℝ) < m+1)).mp a
  have r : (m:ℝ)*f N < sites tr i N := by linarith [Nat.cast_nonneg (α:=ℝ) (f N)]
  exact_mod_cast r

#print axioms LinkVolume.sites_pos
#print axioms LinkVolume.sites_grow
#print axioms LinkVolume.Vanishing
#print axioms LinkVolume.thin_iff

end LinkVolume
end
