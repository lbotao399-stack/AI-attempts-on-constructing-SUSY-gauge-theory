import CappedModes.Probability

/-! An exact criterion at fixed source degree. A uniform bound on the comparison ratio is equivalent to one positive lower quantile, including when the vacuum vanishes on a sector. -/
namespace XuGap.CappedModes
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GaugeMass MeasureTheory Filter
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (lo : 2 ≤ n) (even : Even n) (r : ℝ) (hr : 0 < r) (u : r ≤ 1) (k : ℕ)
local notation "D" => overlap U
local notation "law" => linkMeasure n
local notation "Z" => Complex.re (denominator (n:=n) β masslessTuning)
variable (θ : ℝ) (hθ : 0 < θ) (w : θ ≤ 1)
local notation "M" => total (n:=n) β r k
local notation "G" => mass (n:=n) β r k θ
local notation "P" => fraction (n:=n) β r k θ
local notation "V" => fun A : Config n => ModeProduct.density β A 0
local notation "Q" => fun A : Config n => density β A r k
local notation "E" => gap n (θ*r)

include lo even hr u

theorem sufficient (δ : ℝ) (hδ : 0 < δ) (y : 0 < θ) (v : θ ≤ 1) (e : δ ≤ P) :
    M ≤ (δ * θ^k)⁻¹ * Z := by
  have d := (mul_le_mul_of_nonneg_right e (pow_pos y k).le).trans
    (floor β lo even r hr u k θ y v)
  rw [le_inv_mul_iff₀ (mul_pos hδ (pow_pos y k))]
  exact (le_div_iff₀ (positive β lo even r hr u k)).mp d

theorem necessary (hk : 1 ≤ k) (C : ℝ) (hc : 1 ≤ C) (e : M ≤ C * Z) :
    1/(2*C) ≤ fraction (n:=n) β r k (1/(2*C)) := by
  have d := positive β lo even r hr u k
  have b : 0 < C := zero_lt_one.trans_le hc
  have p : 0 < 1/(2*C) := by positivity
  have j := ceiling β lo even r hr u k _ p hk
  have v := (probability β lo even r hr u k (1/(2*C))).1
  have a : 1 / C ≤ Z / M := (div_le_div_iff₀ b d).mpr (by rwa [one_mul,mul_comm Z C])
  have i : 1/C = 2 * (1/(2*C)) := by field_simp
  rw [i] at a
  linarith only [a,j,mul_nonneg v p.le]

end

/-! The equivalence on the actual U1 stages uses one threshold and probability margin for the whole family. -/
section
open ActualFiniteSU2OverlapU01
variable (f : ActualU1FiniteStages) (k : ℕ)
    (ha : ∀ j, (f j).spacing ≤ 1) (hk : 1 ≤ k)
local notation "spacing" => fun j => Real.sqrt (FixedRegulator.spacing (f j))
local notation "M" => fun j => total (n:=Geometry.n (FixedRegulator.geometry (f j))) (FixedRegulator.beta (f j)) (spacing j) k
local notation "P" => fun j => fraction (n:=Geometry.n (FixedRegulator.geometry (f j))) (FixedRegulator.beta (f j)) (spacing j) k
local notation "Z" => fun j => Complex.re (actualU1VacuumDenominator (f j))

include ha in
theorem scale (j : ℕ) : spacing j ≤ 1 := by
  simpa using Real.sqrt_le_sqrt (ha j)

include ha hk in
theorem uniform :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ j, M j ≤ C * Z j) ↔
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ j, θ ≤ P j θ := by
  constructor
  · rintro ⟨C,hC,h⟩
    have c := zero_lt_one.trans_le hC
    refine ⟨1/(2*C),by positivity,(div_le_one (by positivity)).mpr (by linarith),fun j => ?_⟩
    exact necessary (f j).beta (f j).geometry.lower (f j).geometry.even _
      (Real.sqrt_pos.mpr (f j).spacing_pos) (scale f ha j) k hk C hC (h j)
  rintro ⟨θ,b,v,h⟩
  refine ⟨(θ * θ^k)⁻¹,?_,fun j => ?_⟩
  · exact one_le_inv₀ (by positivity) |>.mpr
      ((mul_le_of_le_one_right b.le (pow_le_one₀ b.le v)).trans v)
  exact sufficient (f j).beta (f j).geometry.lower (f j).geometry.even _
    (Real.sqrt_pos.mpr (f j).spacing_pos) (scale f ha j) k θ θ b b v (h j)

end

end
end XuGap.CappedModes
#print axioms XuGap.CappedModes.sufficient
#print axioms XuGap.CappedModes.necessary
#print axioms XuGap.CappedModes.scale
#print axioms XuGap.CappedModes.uniform
