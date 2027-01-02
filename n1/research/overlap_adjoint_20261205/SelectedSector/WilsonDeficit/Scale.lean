import WilsonDeficit.Moment

/-! A cutoff-dependent lower bound for every normalized mass partial sum of degree at least two, with the physical denominator unchanged. -/
namespace XuGap.WilsonDeficit
noncomputable section
open scoped BigOperators

section
open Polynomial ActualFiniteSU2OverlapU01
open MassPolynomial (pf)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "N" => Fintype.card (Slot n)
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "p" => pf U
open MeasureTheory ActualU2GaugeMass
open MassPolynomial (density moment series)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "Z₂" => moment (n:=n) β 2
variable (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (hj : 2 ≤ j)

include hn even

theorem weighted : (3/97:ℝ)*(n:ℝ)^4*density β U 0 ≤ density β U 2 := by
  by_cases z : gaugeDensity β U = 0
  · simp [density,z]
  rw [density,density,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (quadratic β U z hn even) (gauge_density_nonnegative β U)

theorem integrated : (3/97:ℝ)*(n:ℝ)^4 * Z ≤ Z₂ := by
  have lo : 2 ≤ n := by omega
  rw [← show moment (n:=n) β 0 = Z from MassPolynomial.zero β,moment,moment,← integral_const_mul]
  exact integral_mono ((MassPolynomial.integrable β lo even 0).const_mul _)
    (MassPolynomial.integrable β lo even 2) (fun A => weighted β A hn even)

theorem susceptibility : (3/97:ℝ)*(n:ℝ)^4 ≤ Z₂ / Z :=
  (le_div_iff₀ (BareBound.zero_mass β (by omega : 2 ≤ n) even)).mpr (integrated β hn even)

include ha hj in
theorem growth :
    1+(3/97:ℝ)*(n:ℝ)^4*a^2 ≤ series (n:=n) β j a / Z := by
  have lo : 2 ≤ n := by omega
  have b : (Finset.range 3) ⊆ Finset.range (j+1) := Finset.range_mono (by omega)
  have v : series (n:=n) β 2 a ≤ series (n:=n) β j a :=
    Finset.sum_le_sum_of_subset_of_nonneg b (fun i _ _ =>
      mul_nonneg (MassPolynomial.moment_nonnegative β lo even i) (pow_nonneg ha _))
  have t : 0 ≤ moment (n:=n) β 1 * a :=
    mul_nonneg (MassPolynomial.moment_nonnegative β lo even 1) ha
  rw [le_div_iff₀ (BareBound.zero_mass β lo even)]
  refine le_trans ?_ v
  simp only [series,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    MassPolynomial.zero,pow_zero,pow_one,mul_one]
  linarith only [mul_le_mul_of_nonneg_right (integrated β hn even) (sq_nonneg a),t]

end

/-! At fixed positive period the normalized partial sum for comparison mass equal to the spacing grows at least quadratically in the side. -/
section
open Polynomial ActualFiniteSU2OverlapU01
open MassPolynomial (pf)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
open MeasureTheory ActualU2GaugeMass Filter
open MassPolynomial (density moment series)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 2 ≤ j)
local notation "cost" => series (n:=n) β j a / Z

include hn even ha hj in
theorem fixed (L : ℝ) (period : (n:ℝ) * a = L) :
    1+(3/97:ℝ)*L^2*(n:ℝ)^2 ≤ cost := by
  rw [← period]
  refine le_trans (le_of_eq ?_) (growth β hn even a ha.le j hj)
  ring

theorem diverges {B : ℕ → ℝ} {a : ℕ → ℝ} (side : ℕ → ℕ)
    [nz : ∀ i, NeZero (side i)]
    (l : ∀ i, 3 ≤ side i) (v : ∀ i, Even (side i))
    (q : Tendsto side atTop atTop) (b : ∀ i, 0 < a i)
    (L : ℝ) (hL : 0 < L) (period : ∀ i, (side i:ℝ) * a i = L)
    (d : 2 ≤ j) :
    Tendsto (fun i => series (n:=side i) (B i) j (a i) /
      (denominator (n:=side i) (B i) masslessTuning).re) atTop atTop := by
  have x : Tendsto (fun i => (side i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp q
  have y : Tendsto (fun i => (3/97:ℝ)*L^2*(side i:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp x).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono (fun i => ?_) y
  exact (le_add_of_nonneg_left zero_le_one).trans
    (fixed (B i) (l i) (v i) (a i) (b i) j d L (period i))

end

end
end XuGap.WilsonDeficit
#print axioms XuGap.WilsonDeficit.weighted
#print axioms XuGap.WilsonDeficit.integrated
#print axioms XuGap.WilsonDeficit.susceptibility
#print axioms XuGap.WilsonDeficit.growth
#print axioms XuGap.WilsonDeficit.fixed
#print axioms XuGap.WilsonDeficit.diverges
