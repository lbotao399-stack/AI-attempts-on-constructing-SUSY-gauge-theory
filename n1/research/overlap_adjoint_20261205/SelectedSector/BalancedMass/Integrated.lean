import BalancedMass.Fourth

/-! For k unrestricted positions it suffices to keep mass coefficients through the integer part of (k+3)/2, with the same constant one. -/
namespace XuGap.BalancedMass
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (k : ℕ)

include g even in
theorem divisors : Stable (pf U) := by
  have a := MassPolynomial.stable_prod Finset.univ (fun i => C (d i) + C (1-d i)*X^2)
    (fun i => MassPolynomial.factor _ (ModeProduct.nonnegative D i)
      (ModeProduct.interval D (ModeProduct.dirac U) i))
  rw [← MassPolynomial.fourth β U g even] at a
  exact fun p h => a p (dvd_trans h (dvd_pow_self _ (by decide)))

theorem small_block (s : Finset (Slot n)) :
    SmallFactors (MassPolynomial.block U s) :=
  blocks s _ (fun i => factor (d i))

include g lo even hm u

theorem bound :
    ModeProduct.leading D k * (Real.sqrt m)^k ≤
      eval m (truncate ((k+3)/2) (pf U)) := by
  by_cases z : k ≤ Fintype.card (Slot n)
  · obtain ⟨s,j,_,e⟩ := ModeProduct.largest D k z
    have b : (MassPolynomial.block U s).natDegree ≤ 2*k := by
      rw [← j]
      exact MassPolynomial.block_degree _ _
    have t := fourth m hm.le u (divisors β U g even)
      (MassPolynomial.at_one β U g lo even) k _ _
        (MassPolynomial.split β U g even s).symm (small_block U s) b
    rw [MassPolynomial.normalized,mul_one,MassPolynomial.constant_term] at t
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0)
      (MassPolynomial.truncate_nonneg (positive β U g lo even) _ _ hm.le)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hm.le u b)
      (Finset.prod_nonneg (fun i _ => ModeProduct.nonnegative D i))).trans t.2)
    rw [e,mul_pow,← Finset.prod_pow,← pow_mul,mul_comm k 4,pow_mul,
      show (Real.sqrt m)^4 = m^2 by
        rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt hm.le],← pow_mul,mul_comm]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => ModeProduct.root (ModeProduct.nonnegative D i))
  · rw [ModeProduct.overfull D k (Nat.lt_of_not_ge z)
      (fun i => ModeProduct.unit (ModeProduct.interval D (ModeProduct.dirac U) i)),zero_mul]
    exact MassPolynomial.truncate_nonneg (positive β U g lo even) _ _ hm.le

end

/-! Balanced finite coefficient control after integrating over the physical gauge law. All coefficients are those of the original partition polynomial. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
open MassPolynomial (Aligned Stable truncate partial_lower positive pf value)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D
open ActualU2GaugeMass MeasureTheory Filter
variable (j : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
open MassPolynomial (series moment)
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (k : ℕ)
local notation "total" => ∫ A : Config n, ModeProduct.density β A k ∂law

include lo even hm u

theorem integrated :
    total ≤ series (n:=n) β ((k+3)/2) m / (Real.sqrt m)^k := by
  have h (i : ℕ) (_ : i ∈ Finset.range ((k+3)/2+1)) :=
    (MassPolynomial.integrable β lo even i).mul_const (m^i)
  rw [le_div_iff₀ (by positivity),← integral_mul_const,
    ← MassPolynomial.exchange β lo even ((k+3)/2) m]
  refine integral_mono ((ModeProduct.integrable β k).mul_const _) ?_ ?_
  · simp only [MassPolynomial.evaluate,Finset.mul_sum,← mul_assoc]
    exact integrable_finsetSum _ h
  intro A
  change ModeProduct.density β A k * (Real.sqrt m)^k ≤ _
  rw [ModeProduct.density,mul_assoc]
  by_cases w : gaugeDensity β A = 0
  · simp [w]
  exact mul_le_mul_of_nonneg_left (bound β A w lo even m hm u k)
    (gauge_density_nonnegative β A)

theorem normalized_mass :
    total / Z masslessTuning ≤ (∑ i ∈ Finset.range ((k+3)/2+1),
      (moment (n:=n) β i / Z masslessTuning) * m^i) / (Real.sqrt m)^k := by
  have v := div_le_div_of_nonneg_right (integrated β lo even m hm u k)
    (BareBound.zero_mass β lo even).le
  rw [div_right_comm _ _ (Complex.re (denominator (n:=n) β masslessTuning)),
    series,Finset.sum_div] at v
  simp only [div_mul_eq_mul_div]
  exact v

end

end
end XuGap.BalancedMass
#print axioms XuGap.BalancedMass.divisors
#print axioms XuGap.BalancedMass.small_block
#print axioms XuGap.BalancedMass.bound
#print axioms XuGap.BalancedMass.integrated
#print axioms XuGap.BalancedMass.normalized_mass
