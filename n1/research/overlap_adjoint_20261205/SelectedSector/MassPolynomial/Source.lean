import MassPolynomial.Coefficients

/-! Identify the integrated coefficients with the literal denominator polynomial at every real mass. Neither a pointwise Pfaffian nor its coefficients are divided by the massless vacuum. -/
namespace XuGap.MassPolynomial
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
open ActualU2GaugeMass MeasureTheory Filter
variable (j : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "N" => Fintype.card (Slot n) / 2
local notation "z" => moment (n:=n) β

def series (m : ℝ) := ∑ i ∈ Finset.range (j+1), z i * m^i

theorem zero :
    moment (n:=n) β 0 = Z masslessTuning := by
  rw [moment,← show (∫ A : Config n, BlockNoise.vacuum β masslessTuning A ∂law) =
      Z masslessTuning from BlockNoise.vacuum_total β masslessTuning]
  exact integral_congr_ae (Eventually.of_forall fun A => by
    change density β A 0 = BlockNoise.vacuum β masslessTuning A
    rw [density,coeff_zero_eq_eval_zero,value,MassPair.weight]
    rfl)

include lo even

theorem exchange (m : ℝ) :
    (∫ A : Config n, gaugeDensity β A * eval m (truncate j (pf A)) ∂law)
      = series (n:=n) β j m := by
  have h (i : ℕ) (_ : i ∈ Finset.range (j+1)) := (integrable β lo even i).mul_const (m^i)
  simp only [evaluate,Finset.mul_sum,← mul_assoc]
  change (∫ A : Config n, ∑ i ∈ Finset.range (j+1), density β A i * m^i ∂law) = _
  rw [integral_finsetSum _ h]
  simp only [integral_mul_const,series,moment]

theorem partition (m : ℝ) :
    Z m = series (n:=n) β N m := by
  have d : (∫ A : Config n, BlockNoise.vacuum β m A ∂law) = Z m :=
    BlockNoise.vacuum_total β m
  rw [← d,← exchange β lo even N m]
  apply integral_congr_ae
  refine Eventually.of_forall (fun A => ?_)
  rw [MassPair.weight]
  by_cases w : gaugeDensity β A = 0
  · simp [w]
  dsimp only
  rw [evaluate,← eval_eq_sum_range' (Nat.lt_succ_of_le (degree β A w even)) m,value]

omit lo in
theorem negligible (a : N < j) : z j = 0 := by
  rw [moment]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall (fun A => ?_)
  change density β A j = 0
  by_cases w : gaugeDensity β A = 0
  · simp [density,w]
  rw [density,coeff_eq_zero_of_natDegree_lt ((degree β A w even).trans_lt a),mul_zero]

end

/-! Integrated control of the sharp product using only the low coefficients of the actual denominator. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
local notation "d" => ModeProduct.spectrum D
open ActualU2GaugeMass MeasureTheory Filter
variable (j : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (k : ℕ)
local notation "total" => ∫ A : Config n, ModeProduct.density β A k ∂law

include lo even

theorem sum_nonnegative (a : 0 ≤ m) : 0 ≤ series (n:=n) β j m :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (moment_nonnegative β lo even i) (pow_nonneg a _))

theorem dominates (a : 0 ≤ m) :
    series (n:=n) β j m ≤ Z m := by
  rw [series,partition β lo even,series]
  by_cases e : j ≤ Fintype.card (Slot n) / 2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => mul_nonneg (moment_nonnegative β lo even i) (pow_nonneg a _))
  apply le_of_eq
  symm
  exact Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ t => by
    rw [negligible β even i (by rw [Finset.mem_range] at t; omega),zero_mul])

include hm u in
theorem integrated :
    total ≤ series (n:=n) β (2*k) m / (Real.sqrt m)^k := by
  have h (i : ℕ) (_ : i ∈ Finset.range (2*k+1)) := (integrable β lo even i).mul_const (m^i)
  rw [le_div_iff₀ (by positivity),← integral_mul_const,← exchange β lo even (2*k) m]
  refine integral_mono ((ModeProduct.integrable β k).mul_const _) ?_ ?_
  · simp only [evaluate,Finset.mul_sum,← mul_assoc]
    exact integrable_finsetSum _ h
  intro A
  change ModeProduct.density β A k * (Real.sqrt m)^k ≤ _
  rw [ModeProduct.density,mul_assoc]
  by_cases w : gaugeDensity β A = 0
  · simp [w]
  exact mul_le_mul_of_nonneg_left (truncated β A w lo even m hm u k)
    (gauge_density_nonnegative β A)

end

/-! Only the first finite list of physical mass coefficients is needed for mixed source and path bounds. They are taken before division by the original massless partition. -/
section
open ActualFiniteSU2OverlapU01 ActualU2ChargeOrientation ActualU2VacuumSign
open Polynomial
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n)
local notation "D" => overlap U
open ActualU2GaugeMass MeasureTheory Filter
variable (j : ℕ)
local notation "law" => linkMeasure n
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
variable (m : ℝ) (hm : 0 < m) (u : m ≤ 1) (k : ℕ)
open OrderedBound (length)
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β)
    (q : ActualU1FiniteSourceRequest ⟨⟨n,lo,even⟩,a,ha,β,hβ⟩)
    (r : ∀ i, BareBound.BoundedRow (fun U => q.rows U i))
    (B : Fin q.degree → ℝ)
    (s : Finset (Fin q.degree))
    (b : ∀ U i, i ∈ s → length (q.rows U i) ≤ B i)
    (e : ∀ U i, i ∉ s → ∃ f : Slot n → ℂ,
      q.rows U i = equationRow a masslessTuning U f ∧ a * Real.sqrt a * length f ≤ B i)
local notation "W" => BlockNoise.word lo even a ha β hβ q
local notation "cost" => (∏ i, B i) / (Real.sqrt m)^s.card
local notation "base" => Z masslessTuning
local notation "part" => series (n:=n) β (2*s.card) m
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {ρ d H : Config n → Y → ℝ} (L : PathMaximum.Law μ ρ d H)
    (E : Set (Config n × Y)) (hE : MeasurableSet E)
    {t : ℝ} (forced : ∀ x ∈ E, t ≤ H x.1 x.2)
local notation "joint" => Measure.prod (linkMeasure n) μ

include b e

theorem rows_nonnegative : 0 ≤ ∏ i, B i := by
  refine Finset.prod_nonneg (fun i _ => ?_)
  by_cases d₀ : i ∈ s
  · exact (OrderedBound.positive _).trans (b (identityConfig n) i d₀)
  obtain ⟨f,_,u₀⟩ := e (identityConfig n) i d₀
  exact (mul_nonneg (by positivity) (OrderedBound.positive _)).trans u₀

include r hm u

theorem absolute : (∫ A, ‖W A‖ ∂law) ≤ part * cost := by
  refine (ModeProduct.absolute β lo even a ha hβ q r B s b e).trans ?_
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (integrated β lo even m hm u s.card)
    (rows_nonnegative β lo even a ha hβ q B s b e)

theorem normalized_source : ‖actualU1SourceFunctional _ q‖ ≤ part * cost / base := by
  have hn := BareBound.zero_mass β lo even
  change ‖(∫ A, W A ∂law) / denominator (n:=n) β masslessTuning‖ ≤ _
  rw [norm_div,← BareBound.denominator_cast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    (absolute β lo even m hm u a ha hβ q r B s b e)) hn.le

include L hE forced in
theorem crossing :
    (∫ x in E, ‖ρ x.1 x.2 • W x.1‖ ∂joint) / base ≤
      Real.exp (-t) * (part * cost) / base := by
  refine (ModeProduct.crossing β lo even a ha hβ q r B s b e L E hE forced).trans ?_
  refine div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (BareBound.zero_mass β lo even).le
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (integrated β lo even m hm u s.card)
    (rows_nonnegative β lo even a ha hβ q B s b e)

end

end
end XuGap.MassPolynomial
#print axioms XuGap.MassPolynomial.series
#print axioms XuGap.MassPolynomial.zero
#print axioms XuGap.MassPolynomial.exchange
#print axioms XuGap.MassPolynomial.partition
#print axioms XuGap.MassPolynomial.negligible
#print axioms XuGap.MassPolynomial.sum_nonnegative
#print axioms XuGap.MassPolynomial.dominates
#print axioms XuGap.MassPolynomial.integrated
#print axioms XuGap.MassPolynomial.rows_nonnegative
#print axioms XuGap.MassPolynomial.absolute
#print axioms XuGap.MassPolynomial.normalized_source
#print axioms XuGap.MassPolynomial.crossing
