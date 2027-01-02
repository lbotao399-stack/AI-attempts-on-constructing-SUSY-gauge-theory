import RelativeWord.Compare

/-! An uncontracted row costs at most the inverse square root of the positive mass. An equation insertion costs no inverse mass, with the original spacing unchanged. -/
namespace XuGap.RelativeWord
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU2VacuumSign ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
local notation "Z" => ((1-m:ℝ):ℂ) • (1-D)
local notation "T" => binMatrix Z
open OrderedBound Matrix
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
    (lo : 2 ≤ n) (even : Even n)
variable (a : ℝ) (ha : 0 ≤ a) (f : Slot n → ℂ)

include g hm u

theorem raw : length (f ᵥ* T) ≤ (Real.sqrt m)⁻¹ * length f :=
  (right _ _).trans (mul_le_mul_of_nonneg_right (cost β U g m hm u) (positive f))

theorem gluino_cost :
    length ((smearedGluinoRow a f) ᵥ* T) ≤
      (Real.sqrt m)⁻¹ * (a^2 * Real.sqrt a * length f) := by
  rw [← gluino]
  exact raw β U g m hm u _

include ha in
theorem equation_cost :
    length ((equationRow a masslessTuning U f) ᵥ* T) ≤ a * Real.sqrt a * length f := by
  change length (((((a * Real.sqrt a : ℝ):ℂ) • (f ᵥ* massive U masslessTuning))) ᵥ* T) ≤ _
  rw [massive_zero,smul_vecMul,vecMul_vecMul]
  change length (fun i => ((a * Real.sqrt a : ℝ):ℂ) * (f ᵥ* (D*T)) i) ≤ _
  rw [OrderedBound.scalar,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((right _ _).trans (mul_le_of_le_one_left
    (positive f) (derivative β U g m hm u))) (by positivity)

end

/-! Take the auxiliary mass down to zero only on the right of the inequality. The physical word on the left was massless throughout. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU2VacuumSign ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
local notation "Z" => ((1-m:ℝ):ℂ) • (1-D)
local notation "T" => binMatrix Z
open OrderedBound Matrix
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
    (lo : 2 ≤ n) (even : Even n)

open Filter Topology
variable (B : Fin k → ℝ)
include g lo even

theorem majorized (b : ∀ j, length (F j ᵥ* T) ≤ B j) (hm : 0 < m) (u : m ≤ 1) :
    ‖fieldWord U masslessTuning k F‖ ≤
      (vacuum U m).re * ∏ j, B j :=
  (compare β U g m hm u F lo even).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => positive _) (fun j _ => b j))
      (actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g m hm u).le)

theorem endpoint
    (b : ∀ m : ℝ, 0 < m → m ≤ 1 → ∀ j,
      length (F j ᵥ* binMatrix (((1-m:ℝ):ℂ) • (1-D))) ≤ B j) :
    ‖fieldWord U masslessTuning k F‖ ≤
      (vacuum U masslessTuning).re * ∏ j, B j := by
  have c : Continuous (fun m : ℝ => (vacuum U m).re * ∏ j, B j) :=
    (Complex.continuous_re.comp (vacuum_mass_continuous U)).mul continuous_const
  refine ge_of_tendsto (c.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)) ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with m e
  exact majorized β U g m F lo even B (b m e.1 e.2) e.1 e.2

end

/-! The entire equation word, of every degree, vanishes on the massless vacuum zero set and is dominated without dividing there. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU2VacuumSign ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
local notation "Z" => ((1-m:ℝ):ℂ) • (1-D)
local notation "T" => binMatrix Z
open OrderedBound Matrix
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
    (lo : 2 ≤ n) (even : Even n)
variable (a : ℝ) (ha : 0 ≤ a) (f : Slot n → ℂ)

include g lo even ha in
theorem equation :
    ‖fieldWord U masslessTuning k (fun j => equationRow a masslessTuning U (F j))‖ ≤
      (vacuum U masslessTuning).re * ∏ j, a * Real.sqrt a * length (F j) :=
  endpoint β U g _ lo even _ fun m hm u j => equation_cost β U g m hm u a ha (F j)

include g lo even ha in
theorem zero (h : vacuum U masslessTuning = 0) :
    fieldWord U masslessTuning k (fun j => equationRow a masslessTuning U (F j)) = 0 := by
  have e := equation β U g F lo even a ha
  rw [h,Complex.zero_re,zero_mul] at e
  exact norm_le_zero_iff.mp e

include g lo even hm u in
theorem ordinary :
    ‖fieldWord U masslessTuning k F‖ ≤
      (vacuum U m).re * ∏ j, (Real.sqrt m)⁻¹ * length (F j) :=
  majorized β U g m F lo even _ (fun j => raw β U g m hm u (F j)) hm u

end

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.raw
#print axioms XuGap.RelativeWord.gluino_cost
#print axioms XuGap.RelativeWord.equation_cost
#print axioms XuGap.RelativeWord.majorized
#print axioms XuGap.RelativeWord.endpoint
#print axioms XuGap.RelativeWord.equation
#print axioms XuGap.RelativeWord.zero
#print axioms XuGap.RelativeWord.ordinary
