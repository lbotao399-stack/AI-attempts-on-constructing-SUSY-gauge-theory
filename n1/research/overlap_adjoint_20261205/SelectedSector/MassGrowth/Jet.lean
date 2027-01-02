import MassGrowth.Adjacent

/-! The integrated recurrence keeps every coefficient and the original massless partition. -/
namespace XuGap.MassGrowth
noncomputable section
open scoped BigOperators

section
open Polynomial ActualFiniteSU2OverlapU01
open MassPolynomial (pf)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "p" => pf U
local notation "N" => Fintype.card (Slot n)
open MeasureTheory ActualU2GaugeMass
open MassPolynomial (density moment series)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "z" => moment (n:=n) β
local notation "S" => (3/49:ℝ)*(n:ℝ)^4
variable (j : ℕ)

include hn even

theorem weighted : (S-j) * density β U j ≤ (j+2:ℝ) * density β U (j+2) := by
  by_cases h : gaugeDensity β U = 0
  · simp [density,h]
  rw [density,density,mul_left_comm,mul_left_comm (j+2:ℝ)]
  exact mul_le_mul_of_nonneg_left (actual β U h hn even j) (gauge_density_nonnegative β U)

theorem recurrence : (S-j) * z j ≤ (j+2:ℝ) * z (j+2) := by
  have lo : 2 ≤ n := by omega
  rw [moment,moment,← integral_const_mul,← integral_const_mul]
  exact integral_mono ((MassPolynomial.integrable β lo even j).const_mul _)
    ((MassPolynomial.integrable β lo even (j+2)).const_mul _)
    (fun A => weighted β A hn even j)

variable (l : ℕ) (hl : 0 < l) (room : 4*(l:ℝ) ≤ (3/49:ℝ)*(n:ℝ)^4)

include hl room in
theorem step (h : j < l) :
    ((3:ℝ)/(196*l)*n^4) * z (2*j) ≤ z (2*(j+1)) := by
  have b : 0 < (l:ℝ) := by positivity
  have c : (j:ℝ)+1 ≤ l := by exact_mod_cast h
  have h₀ := MassPolynomial.moment_nonnegative β (by omega : 2 ≤ n) even (2*j)
  have h₁ := MassPolynomial.moment_nonnegative β (by omega : 2 ≤ n) even (2*j+2)
  have a := recurrence β hn even (2*j)
  rw [Nat.cast_mul,Nat.cast_ofNat] at a
  rw [Nat.mul_add, Nat.mul_one,div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have f := mul_le_mul_of_nonneg_right (show S/2 ≤ S-2*j by linarith only [c,room]) h₀
  have y := mul_le_mul_of_nonneg_right (show 2*(j:ℝ)+2 ≤ 2*l by linarith only [c]) h₁
  linarith only [f,a,y]

end

/-! All even coefficients up to the indicated order grow at least as the corresponding power of the number of sites. -/
section
open Polynomial ActualFiniteSU2OverlapU01
open MassPolynomial (pf)
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (hn : 3 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "p" => pf U
local notation "N" => Fintype.card (Slot n)
open MeasureTheory ActualU2GaugeMass
open MassPolynomial (density moment series)
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "z" => moment (n:=n) β
local notation "S" => (3/49:ℝ)*(n:ℝ)^4
variable (j : ℕ)
variable (l : ℕ) (hl : 0 < l) (room : 4*(l:ℝ) ≤ (3/49:ℝ)*(n:ℝ)^4)
    (m : ℝ) (hm : 0 < m)
local notation "c" => (3:ℝ)/(196*l)
local notation "T" => series (n:=n) β j m / Z

include hn even

theorem one_term (i : ℕ) (u : i ≤ j) (h : 0 < m) : z i * m^i ≤ series (n:=n) β j m :=
  Finset.single_le_sum (f:=fun t => z t * m^t)
    (fun t _ => mul_nonneg (MassPolynomial.moment_nonnegative β (by omega : 2 ≤ n) even t)
      (pow_nonneg h.le _)) (Finset.mem_range.mpr (by omega : i < j+1))

include hm in
theorem start : 1 ≤ T := by
  rw [le_div_iff₀ (BareBound.zero_mass β (by omega : 2 ≤ n) even),one_mul]
  have e := one_term β hn even j m 0 (Nat.zero_le _) hm
  rwa [MassPolynomial.zero,pow_zero,mul_one] at e

include hl room

theorem iterate (q : j ≤ l) :
    (c * n^4)^j * Z ≤ z (2*j) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul,Nat.mul_zero,MassPolynomial.zero]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
      (step β hn even j l hl room q)

include hm in
theorem increase (h : 2*l ≤ j) : c^l * ((n:ℝ)^2*m)^(2*l) ≤ T := by
  rw [le_div_iff₀ (BareBound.zero_mass β (by omega : 2 ≤ n) even)]
  have z₀ := mul_le_mul_of_nonneg_right (iterate β hn even l l hl room le_rfl)
    (pow_pos hm (2*l)).le
  refine le_trans (le_of_eq ?_) (z₀.trans (one_term β hn even j m (2*l) h hm))
  rw [mul_pow,← pow_mul,show 2*(2*l)=4*l by omega,pow_mul (n:ℝ) 4,
    mul_pow c]
  ring

end

end
end XuGap.MassGrowth
#print axioms XuGap.MassGrowth.weighted
#print axioms XuGap.MassGrowth.recurrence
#print axioms XuGap.MassGrowth.step
#print axioms XuGap.MassGrowth.one_term
#print axioms XuGap.MassGrowth.start
#print axioms XuGap.MassGrowth.iterate
#print axioms XuGap.MassGrowth.increase
