import BoundaryWords.GrowthSums
import BoundaryWords.SeaTest

/-! A positive comparison mass chosen separately at each cutoff. Polynomial growth is required only for the inverse mass and one empty partition function ratio. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeDag.Symmetry LatticeDag.OneMap
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {tr : Trajectory} {k r d : ℕ} {R : Renormalization tr}
variable {V : Label} {n : ℕ} [NeZero n] {a m : ℝ}
variable {f g : ℕ → ℝ} {i N : ℕ}
variable {M : ℕ → ℝ}
open LatticeDag.BoundsSplit PairedWords XuGap.ActualU2GaugeMass
variable {D : Notes tr} {z : Constants}

structure Reference (tr : Trajectory) (i : ℕ) (M : ℕ → ℝ) : Prop where
  mass : ∀ᶠ N in atTop, 0 < M N ∧ M N ≤ 1
  inverse : Grows tr (fun N => (M N)⁻¹)
  partition : Grows tr (fun N =>
    ‖denominator (n:=tr.size i N) (tr.β i N) (M N)‖ / ‖denominatorA tr i N‖)

theorem Reference.root (h : Reference tr i M) :
    Grows tr (fun N => (Real.sqrt (M N))⁻¹) := by
  apply h.inverse.mono
  filter_upwards [h.mass] with N e
  have g := Real.sqrt_pos.mpr e.1
  refine ⟨by positivity,(inv_le_inv₀ g e.1).mpr ?_⟩
  exact Real.le_sqrt_of_sq_le (by nlinarith [e.1,e.2])

theorem vacuum_le (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) (U : Config n) :
    ‖(gaugeDensity β U : ℂ) * vacuum U 0‖ ≤ seaDensity β m U := by
  by_cases h : gaugeDensity β U = 0
  · simp [h,seaDensity]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gauge_density_nonnegative β U)]
  apply mul_le_mul_of_nonneg_left _ (gauge_density_nonnegative β U)
  have a := measured_sharp he h p b []
  rw [mon_nil,List.length_nil,pow_zero,mul_one,← show massive U 0 = overlap U by
    simp [massive],← show berezin U 0 1 = berezinOf (charge * massive U 0) 1 from
      by rw [berezin_eq]; rfl,berezin_one] at a
  exact a

theorem vacuum_comparison (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    ‖denominator (n:=n) β 0‖ ≤ ‖denominator (n:=n) β m‖ := by
  rw [← sea_integral he p b β]
  exact norm_integral_le_of_norm_le (sea_integrable _ β m)
    (Eventually.of_forall (vacuum_le he p b β))

theorem Reference.nonzero (h : Reference tr i M) :
    ∀ᶠ N in atTop, denominator (n:=tr.size i N) (tr.β i N) (M N) ≠ 0 := by
  filter_upwards [h.mass] with N e
  exact norm_pos_iff.mp ((norm_pos_iff.mpr (denominatorA_nz tr i N)).trans_le
    (vacuum_comparison (tr.lattice i N).even e.1 e.2 _))

#print axioms BoundaryWords.Reference
#print axioms BoundaryWords.Reference.root
#print axioms BoundaryWords.vacuum_le
#print axioms BoundaryWords.vacuum_comparison
#print axioms BoundaryWords.Reference.nonzero

end BoundaryWords
end
