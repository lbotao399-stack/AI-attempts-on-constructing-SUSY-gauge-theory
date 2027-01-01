import ChargeLimit.FluctLog
import ChargeLimit.VolumePartition
import ChargeLimit.ColdBound

/-! The common vacuum reference for removing the entropy term from the scaled true densities. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

def reference (c : SU2 → ℝ) (N : ℕ+) := Real.log (Laplace.prefactor c (1:GaugeField N) 1)

lemma vacuum_weight (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    Real.log (wilsonWeight β c (1:GaugeField (N*2))) =
      β * (Force.faces N).card + reference c N := by
  have he := Laplace.pointwise β hc (1:GaugeField N) 1
  rw [Laplace.unit,Laplace.integrand,Laplace.cold,mul_zero,Real.exp_zero,mul_one] at he
  rw [he,Real.log_mul (Real.exp_pos _).ne' (Laplace.pre_pos hc N).ne',Real.log_exp,reference]

lemma log_dimension (N : ℕ+) (hb : 0 < β) :
    Real.log ((Real.sqrt β)^dim (Free N)) = (m N:ℝ) * (3/2 * Real.log β) := by
  rw [Real.log_pow,Real.log_sqrt hb.le,Asymptotic.dimension,m]
  push_cast
  ring

include T in
lemma vacuum_entropy (N : ℕ+) (hb : 0 < β)
    (hu : peak β D.valid (1:GaugeField N) = wilsonWeight β c (1:GaugeField (N*2))) :
    Real.log (scaled β c (1:GaugeField N)) - reference c N =
      -(m N:ℝ) * ((Real.log (peak β D.valid (1:GaugeField N)) -
        Real.log (TreeHaar.density β c (1:GaugeField N))) / (m N:ℝ) - 3/2 * Real.log β) := by
  rw [Fluctuation.log_scaled T (Fluctuation.zero T N) hb,Fluctuation.cold,hu,
    vacuum_weight β D.valid,log_dimension N hb]
  have hm := (m_pos N).ne'
  field_simp
  ring

end ChargeLimit.Saddle
