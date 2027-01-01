import ExactContacts.IntegratedDerivative

/-!
# The exact action difference in the original physical energy
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

open LatticeDag.Energy

theorem vacuum_density_A (b : Geometry) (β : ℝ) (U : Config b.n) :
    (gaugeDensity β U : ℂ) * vacuum U 0 = (weight false β U : ℂ) := by
  change _ = (↑(gaugeDensity β U * ‖vacuum U 0‖) : ℂ)
  by_cases h : gaugeDensity β U = 0
  · simp [h]
  have v := Complex.conj_eq_iff_re.mp (vacuum_real β U 0 b.even h)
  rw [Complex.ofReal_mul,←v,Complex.norm_of_nonneg (vacuum_nonnegative _ _ b.even h 0 le_rfl)]

theorem vacuum_density_P (b : Geometry) (β : ℝ) (U : Config b.n) :
    (Magnetic.gaugeDensity β U : ℂ) * Magnetic.berezin U 0 1 = (weight true β U : ℂ) :=
  probe_berezin b β le_rfl zero_le_one U

theorem actual_ratio (b : Geometry) :
    ratio b.n = fun β => mass true b.n β / mass false b.n β := by
  funext β
  have t : (denominator (n:=b.n) β 0).re = mass false b.n β := by
    rw [denominator]
    simp only [vacuum_density_A b,integral_complex_ofReal,weight_mass b,Complex.ofReal_re]
  rw [ratio,t]
  rfl

theorem log_slope (b : Geometry) (P : Bool) (p : 0 ≤ β) :
    logDeriv (mass P b.n) β = 6*(b.n:ℝ)^4 - mean P b.n β := by
  rw [logDeriv_apply,(mass_derivative b P β).deriv,sub_div,
    mul_div_cancel_right₀ _ (positive b P p).ne']
  rfl

theorem action_difference (b : Geometry) (p : 0 ≤ β) :
    logDeriv (ratio b.n) β = mean false b.n β - mean true b.n β := by
  rw [actual_ratio b,logDeriv_div _ (positive b true p).ne' (positive b false p).ne'
    (mass_derivative b true β).differentiableAt (mass_derivative b false β).differentiableAt,
    log_slope b _ p,log_slope b _ p]
  ring

theorem physical_energy (tr : Trajectory) (i N : ℕ) :
    energy tr i N = (3/(4*Real.pi^2)) *
      (mean true (tr.size i N) (tr.β i N) - mean false (tr.size i N) (tr.β i N)) /
        tr.side i^4 := by
  rw [energy,action_difference (tr.lattice i N) (tr.β_nonneg i N)]
  ring

end ExactContacts.Curvature
