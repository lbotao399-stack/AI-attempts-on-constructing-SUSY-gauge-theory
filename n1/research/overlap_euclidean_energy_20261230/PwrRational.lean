import PwrNat

/-!
# Positive rational sampling by the self-adjoint half-step formula
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection
namespace HeatPower
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H}

theorem rational (b : Heat P) (m n : ℕ) (hn : 0 < n) :
    P ((m : ℝ≥0) / n) = cfc (heatPoint ((m : ℝ≥0) / n)) (P 1) := by
  let u : ℝ≥0 := (2 * (n : ℝ≥0))⁻¹
  have k (j : ℕ) : P ((j : ℝ≥0) / n) = P u ^ (2*j) := by
    rw [← time_nat b]
    congr 1
    dsimp [u]
    push_cast
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (by norm_num : (2:ℝ≥0) ≠ 0),
      one_mul,div_eq_mul_inv]
  have one : P 1 = P u ^ (2*n) := by
    simpa [Nat.cast_ne_zero.mpr hn.ne'] using k n
  have h : IsStarNormal (P u) := (time_sa b u).isStarNormal
  rw [k m,one,← cfc_comp_pow _ _ _ (power_cont _).continuousOn h,
      ← cfc_pow_id (R := ℂ) (P u) (2*m) h]
  apply cfc_congr
  intro z hz
  exact (half_power z ((time_sa b u).mem_spectrum_eq_re hz) m n hn).symm

theorem times (s : ℝ≥0) :
    Tendsto (fun n : ℕ => (⌊(s:ℝ) * n⌋₊ : ℝ≥0) / n) atTop (𝓝 s) := by
  apply NNReal.tendsto_coe.mp
  simpa only [NNReal.coe_div,NNReal.coe_natCast,Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop s.coe_nonneg).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

#print axioms HeatPower.rational
#print axioms HeatPower.times
end HeatPower
