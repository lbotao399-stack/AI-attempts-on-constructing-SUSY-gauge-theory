import MassPair.Monotone

/-! Restore the original gauge factor at every field. The comparison weight is bracketed by the actual massless and massive integrands. -/
namespace XuGap.MassPair
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
local notation "P" => comparison U m v
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)

def density := gaugeDensity β U * P
def remainder := min 1 (Matrix.trace (X^2)).re

theorem weight (s : ℝ) : V s U = gaugeDensity β U * p s := by
  rw [BlockNoise.vacuum,WeightedTree.partition,Complex.re_ofReal_mul]

include hm u hv h twice lo even in
theorem bracket :
    V masslessTuning U ≤ density β U m v ∧ density β U m v ≤ V m U := by
  rw [weight,weight,density]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  have d := gauge_density_nonnegative β U
  exact ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp
    (sandwich β U z m hm u v hv h twice lo even).1) d,
    mul_le_mul_of_nonneg_left (upper β U z m hm u v hv h twice lo even) d⟩

include hm u hv h twice lo even in
theorem nonnegative : 0 ≤ density β U m v :=
  (BareBound.vacuum_nonneg β masslessTuning U lo even le_rfl zero_le_one).trans
    (bracket β U m hm u v hv h twice lo even).1

include hm u hv h twice lo even in
theorem control :
    density β U m v - V masslessTuning U ≤ density β U m v * remainder U m := by
  rw [weight,density,← mul_sub,mul_assoc]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (sandwich β U z m hm u v hv h twice lo even).2
    (gauge_density_nonnegative β U)

include hm u hv h twice lo even in
theorem dominated :
    0 ≤ density β U m v * remainder U m ∧ density β U m v * remainder U m ≤ V m U := by
  have a := bracket β U m hm u v hv h twice lo even
  exact ⟨(sub_nonneg.mpr a.1).trans (control β U m hm u v hv h twice lo even),
    (mul_le_of_le_one_right (nonnegative β U m hm u v hv h twice lo even)
      (min_le_left _ _)).trans a.2⟩

end

/-! Measure the true inverse series and fourth-order remainder on the whole original configuration space, using the same totalized series convention. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)

local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))

theorem overlap_borel : Measurable (overlap (n:=n)) := by
  simpa only [massive_zero] using (WeightedTree.massive_measurable (n:=n) masslessTuning)

theorem root_borel : Measurable (fun U : Config n => root U m) := by
  have d : Measurable (fun U : Config n => ((1-m:ℝ):ℂ) • (1-overlap U)) :=
    (measurable_const.sub (overlap_borel (n:=n))).const_smul ((1-m:ℝ):ℂ)
  exact Measurable.tsum fun k => (d.pow_const k).const_smul (signCoeff k:ℂ)

theorem green_borel : Measurable (fun U : Config n => green U m) :=
  (root_borel m).mul (root_borel m)

theorem deficit_borel : Measurable (fun U : Config n => deficit U m) := by
  have d := (overlap_borel (n:=n)).mul (green_borel m)
  exact measurable_const.sub ((continuous_star.measurable.comp d).mul d)

theorem remainder_borel : Measurable (fun U : Config n => remainder U m) := by
  have a : Continuous (fun A : Op n => (Matrix.trace (A^2)).re) := by
    unfold Matrix.trace
    fun_prop
  exact measurable_const.min (a.measurable.comp (deficit_borel m))

theorem density_borel : Measurable (fun U : Config n => density β U m v) := by
  have a (s : ℝ) := Complex.continuous_re.measurable.comp
    (WeightedTree.vacuum_measurable (n:=n) s)
  exact (ActualU1GaugeContinuityU01.gaugeDensity_continuous β).measurable.mul
    (((a m).pow_const 2).div (a v))

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.density
#print axioms XuGap.MassPair.remainder
#print axioms XuGap.MassPair.weight
#print axioms XuGap.MassPair.bracket
#print axioms XuGap.MassPair.nonnegative
#print axioms XuGap.MassPair.control
#print axioms XuGap.MassPair.dominated
#print axioms XuGap.MassPair.overlap_borel
#print axioms XuGap.MassPair.root_borel
#print axioms XuGap.MassPair.green_borel
#print axioms XuGap.MassPair.deficit_borel
#print axioms XuGap.MassPair.remainder_borel
#print axioms XuGap.MassPair.density_borel
