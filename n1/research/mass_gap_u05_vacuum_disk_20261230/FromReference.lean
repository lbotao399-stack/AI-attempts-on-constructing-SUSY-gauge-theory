import SeaDisk.GlobalBound

/-! One massive partition ratio simultaneously bounds all normalized global contact moments, without a restriction on saturation. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}

theorem coefficient_price (hn : Even n) (β : ℝ) (p : 0 < m) (hj : j ≤ pairCount n) :
    ‖(relative n β).coeff j‖ ≤ (‖denominator (n:=n) β m‖ / ‖denominator (n:=n) β 0‖) * m⁻¹^j := by
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos p j),← relative_real]
  exact (relative_bright hn β).single (relative_bound_degree _ _) p.le hj

theorem price_power (a : 1 ≤ t) (g : u ≤ t^b) (c : 0 ≤ v) (q : v ≤ t^k) (p : 0 < j) :
    u * v^j ≤ (t^(b+k))^j := by
  rw [pow_add,mul_pow]
  have e : t ^ b ≤ (t^b)^j := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_pow₀ a (n:=b))
      (show 1 ≤ j from p)
  exact mul_le_mul (g.trans e) (pow_le_pow_left₀ c q j) (pow_nonneg c _)
    (pow_nonneg (pow_nonneg (by linarith) _) _)

theorem global_bound (h : Reference tr i M) : GlobalBound tr i := by
  obtain ⟨b,q⟩ := h.partition
  obtain ⟨k,e⟩ := h.inverse
  refine ⟨b+k,?_⟩
  filter_upwards [h.mass,q,e,scale_ge tr 1] with N p s v a
  have hn := (tr.lattice i N).even
  intro j hj
  apply (global_upper hn _ j _).mpr
  rcases j.eq_zero_or_pos with rfl|g
  · rw [coeff_zero_eq_eval_zero,relative_value,sea_zero,div_self
      (show denominator (n:=tr.size i N) (tr.β i N) 0 ≠ 0 from denominatorA_nz tr i N),
      norm_one,pow_zero]
  exact (coefficient_price hn (tr.β i N) p.1 hj).trans (price_power a
    ((le_abs_self _).trans s) (inv_nonneg.mpr p.1.le) ((le_abs_self _).trans v) g)

theorem contact_iff (tr : Trajectory) (i : ℕ) : GlobalBound tr i ↔ Exclusion tr i :=
  ⟨fun h => (exclusion_iff _ _).mpr ((bare_iff _ _).mpr h.reference),
    fun h => h.reference.elim fun _ a => global_bound a⟩

#print axioms SeaDisk.coefficient_price
#print axioms SeaDisk.price_power
#print axioms SeaDisk.global_bound
#print axioms SeaDisk.contact_iff

end SeaDisk
end
