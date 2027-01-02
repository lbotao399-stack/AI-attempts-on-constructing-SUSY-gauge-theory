import MassGrowth.Jet

/-! Allow the comparison mass to vary arbitrarily. The low coefficient bound and vacuum bound exclude a mass choice with uniform cost at every fixed positive number of unrestricted positions. -/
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
variable (l : ℕ) (hl : 0 < l) (room : 4*(l:ℝ) ≤ (3/49:ℝ)*(n:ℝ)^4)
    (m : ℝ) (hm : 0 < m)
local notation "c" => (3:ℝ)/(196*l)
local notation "T" => series (n:=n) β j m / Z

variable (k : ℕ) (a : ℝ) (ha : 0 < a) (h : 2*l ≤ j) (r : k ≤ 4*l)

include hn even hl room hm h r

theorem bottom : c^l * ((n:ℝ)*Real.sqrt m)^k ≤ T := by
  have cz : 0 ≤ c := by positivity
  have y : c ≤ 1 := by
    have hl₀ : (1:ℝ) ≤ l := by exact_mod_cast hl
    rw [div_le_one (by positivity)]
    linarith only [hl₀]
  have w : 0 ≤ (n:ℝ)*Real.sqrt m := by positivity
  rcases le_total ((n:ℝ)*Real.sqrt m) 1 with u|u
  · exact (mul_le_one₀ (pow_le_one₀ cz y) (pow_nonneg w _) (pow_le_one₀ w u)).trans
      (start β hn even j m hm)
  refine le_trans ?_ (increase β hn even j l hl room m hm h)
  refine mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_right₀ u r) (le_of_eq ?_))
    (pow_nonneg cz _)
  rw [show 4*l=2*(2*l) by omega,pow_mul,mul_pow,Real.sq_sqrt hm.le]

include ha in
theorem obstruction :
    c^l * ((n:ℝ)*Real.sqrt a)^k ≤ T * (Real.sqrt a / Real.sqrt m)^k := by
  have b := mul_le_mul_of_nonneg_right (bottom β hn even j l hl room m hm k h r)
    (show 0 ≤ (Real.sqrt a / Real.sqrt m)^k by positivity)
  rwa [mul_assoc,← mul_pow,mul_assoc,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hm).ne'] at b

end

/-! The balanced partial-sum method cannot give a uniform estimate at fixed physical period. The mass may depend on the stage and the coupling. -/
section
open ActualFiniteSU2OverlapU01 Filter
open MassPolynomial (series)
variable (k : ℕ) (hk : 0 < k)
local notation "order" => ((k+3)/4 : ℕ)
local notation "price" => ((3:ℝ)/(196*(order:ℝ)))^order

include hk

theorem no_choice {n : ℕ} [NeZero n] (β : ℝ) (hn : 3 ≤ n) (even : Even n)
    (m a : ℝ) (hm : 0 < m) (ha : 0 < a) (L : ℝ) (period : (n:ℝ)*a=L)
    (room : 4*(order:ℝ) ≤ (3/49:ℝ)*(n:ℝ)^4) :
    price * Real.sqrt (n*L)^k ≤
      series (n:=n) β ((k+3)/2) m / (denominator (n:=n) β masslessTuning).re *
        (Real.sqrt a / Real.sqrt m)^k := by
  have b : Real.sqrt (n*L) = (n:ℝ)*Real.sqrt a := by
    rw [← period,← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  rw [b]
  exact obstruction β hn even ((k+3)/2) order (by omega) room m hm k a ha (by omega) (by omega)

theorem diverges {B a m : ℕ → ℝ} (side : ℕ → ℕ)
    [nz : ∀ i, NeZero (side i)]
    (lo : ∀ i, 3 ≤ side i) (even : ∀ i, Even (side i))
    (q : Tendsto side atTop atTop) (ha : ∀ i, 0 < a i) (hm : ∀ i, 0 < m i)
    (L : ℝ) (hL : 0 < L) (period : ∀ i, (side i:ℝ)*a i=L) :
    Tendsto (fun i =>
      series (n:=side i) (B i) ((k+3)/2) (m i) /
        (denominator (n:=side i) (B i) masslessTuning).re *
          (Real.sqrt (a i) / Real.sqrt (m i))^k) atTop atTop := by
  have x : Tendsto (fun i => (side i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp q
  have y : Tendsto (fun i => (3/49:ℝ)*(side i:ℝ)^4) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp x).const_mul_atTop (by positivity)
  have hl : 0 < order := by omega
  have z : Tendsto (fun i => price * Real.sqrt ((side i:ℝ)*L)^k) atTop atTop :=
    ((tendsto_pow_atTop hk.ne').comp (Real.tendsto_sqrt_atTop.comp
      (x.atTop_mul_const hL))).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ z
  filter_upwards [y.eventually (eventually_ge_atTop (4*(order:ℝ)))] with i h
  exact no_choice k hk (B i) (lo i) (even i) _ _ (hm i) (ha i) L (period i) h

end

end
end XuGap.MassGrowth
#print axioms XuGap.MassGrowth.bottom
#print axioms XuGap.MassGrowth.obstruction
#print axioms XuGap.MassGrowth.no_choice
#print axioms XuGap.MassGrowth.diverges
