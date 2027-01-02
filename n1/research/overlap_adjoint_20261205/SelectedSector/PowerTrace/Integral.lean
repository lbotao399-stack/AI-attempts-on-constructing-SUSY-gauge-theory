import PowerTrace.Geometric

/-! Restore the gauge density on all fields. Both the high power of the physical inverse trace and the geometric error bound the same comparison. -/
namespace XuGap.PowerTrace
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
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
variable (j : ℕ)
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
local notation "P" => comparison U m v
local notation "Q" => improved U m v j
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)

def density := gaugeDensity β U * Q

def remainder := min
  (density β U m v j * min 1 (Matrix.trace ((X^2)^(2^j:ℕ))).re)
  ((4/5:ℝ)^j * (MassPair.density β U m v - V masslessTuning U))

include hm u hv h twice lo even

theorem bracket :
    V masslessTuning U ≤ density β U m v j ∧
    density β U m v j ≤ MassPair.density β U m v := by
  rw [MassPair.weight,density,MassPair.density]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  have d := gauge_density_nonnegative β U
  exact ⟨mul_le_mul_of_nonneg_left (sub_nonneg.mp
    (sandwich β U z m hm u v hv h twice j lo even).1) d,
    mul_le_mul_of_nonneg_left (cheaper β U z m hm u v hv h j lo even) d⟩

theorem control :
    density β U m v j - V masslessTuning U ≤ remainder β U m v j := by
  rw [remainder,MassPair.weight,density,MassPair.density,← mul_sub,← mul_sub,
    mul_assoc,mul_left_comm ((4/5:ℝ)^j)]
  by_cases z : gaugeDensity β U = 0
  · simp [z]
  have d := gauge_density_nonnegative β U
  exact le_min (mul_le_mul_of_nonneg_left
      (sandwich β U z m hm u v hv h twice j lo even).2 d)
    (mul_le_mul_of_nonneg_left (geometric β U z m hm u v hv h twice j lo even) d)

theorem dominated :
    0 ≤ remainder β U m v j ∧ remainder β U m v j ≤ density β U m v j := by
  have a := bracket β U m hm u v hv h twice j lo even
  have b := (BareBound.vacuum_nonneg β masslessTuning U lo even le_rfl zero_le_one).trans a.1
  exact ⟨(sub_nonneg.mpr a.1).trans (control β U m hm u v hv h twice j lo even),
    (min_le_left _ _).trans (mul_le_of_le_one_right b (min_le_left _ _))⟩

end

/-! The correcting determinant is a continuous polynomial expression in the measurable defect. No ordered eigenbasis enters the integrands. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (j : ℕ)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v j
local notation "err" => fun A : Config n => remainder β A m v j
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))


theorem density_borel : Measurable w := by
  have a : Continuous (fun A : Op n => (correction (A^2) j).det.re) :=
    Complex.continuous_re.comp ((continuous j).comp (continuous_id.pow 2)).matrix_det
  have d := (MassPair.density_borel (n:=n) β m v).div
    (a.measurable.comp (MassPair.deficit_borel m))
  simp only [density,improved,← mul_div_assoc]
  exact d

theorem remainder_borel : Measurable err := by
  have a : Continuous (fun A : Op n => (Matrix.trace ((A^2)^(2^j:ℕ))).re) := by
    unfold Matrix.trace
    fun_prop
  have z : Measurable (V masslessTuning) := Complex.continuous_re.measurable.comp
    (WeightedTree.partition_measurable β masslessTuning)
  exact ((density_borel β m v j).mul (measurable_const.min
    (a.measurable.comp (MassPair.deficit_borel m)))).min
      (measurable_const.mul ((MassPair.density_borel β m v).sub z))

end

/-! At the original Haar integral the same geometric estimate holds for the full comparison and for its integrated remainder. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
variable (j : ℕ)
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v j
local notation "err" => fun A : Config n => remainder β A m v j

include hm u hv h twice lo even

theorem density_int : Integrable w law := by
  refine (MassPair.density_int β m hm u v hv h twice lo even).mono'
    (density_borel β m v j).aestronglyMeasurable (Eventually.of_forall (fun A => ?_))
  have d := bracket β A m hm u v hv h twice j lo even
  rw [Real.norm_of_nonneg
    ((BareBound.vacuum_nonneg β masslessTuning A lo even le_rfl zero_le_one).trans d.1)]
  exact d.2

theorem error_int : Integrable err law := by
  refine (density_int β m hm u v hv h twice j lo even).mono'
    (remainder_borel β m v j).aestronglyMeasurable (Eventually.of_forall (fun A => ?_))
  have d := dominated β A m hm u v hv h twice j lo even
  rw [Real.norm_of_nonneg d.1]
  exact d.2

theorem integral :
    0 ≤ (∫ A, w A ∂law) - Z masslessTuning ∧
    (∫ A, w A ∂law) - Z masslessTuning ≤ ∫ A, err A ∂law := by
  have i := density_int β m hm u v hv h twice j lo even
  have z := BlockNoise.vacuum_int (n:=n) β masslessTuning
  dsimp only
  rw [← BlockNoise.vacuum_total,← integral_sub i z]
  exact ⟨integral_nonneg (fun A => sub_nonneg.mpr
    (bracket β A m hm u v hv h twice j lo even).1),
    integral_mono (i.sub z) (error_int β m hm u v hv h twice j lo even)
      (fun A => control β A m hm u v hv h twice j lo even)⟩

theorem rate :
    (∫ A, err A ∂law) ≤ (4/5:ℝ)^j *
      ((∫ A, MassPair.density β A m v ∂law) - Z masslessTuning) := by
  have i := MassPair.density_int β m hm u v hv h twice lo even
  have z := BlockNoise.vacuum_int (n:=n) β masslessTuning
  dsimp only
  rw [← BlockNoise.vacuum_total,← integral_sub i z,← integral_const_mul]
  exact integral_mono (error_int β m hm u v hv h twice j lo even)
    ((i.sub z).const_mul _) (fun _ => min_le_right _ _)

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.density
#print axioms XuGap.PowerTrace.remainder
#print axioms XuGap.PowerTrace.bracket
#print axioms XuGap.PowerTrace.control
#print axioms XuGap.PowerTrace.dominated
#print axioms XuGap.PowerTrace.density_borel
#print axioms XuGap.PowerTrace.remainder_borel
#print axioms XuGap.PowerTrace.density_int
#print axioms XuGap.PowerTrace.error_int
#print axioms XuGap.PowerTrace.integral
#print axioms XuGap.PowerTrace.rate
