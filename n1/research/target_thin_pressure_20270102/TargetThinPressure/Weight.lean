import TargetThinPressure.Native

/-! Take the physical vacuum functional on the original links, before any change of measure. The orientation converts its real part to an absolute norm. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory TargetThinGluino TargetThinNull TargetThinAnnihilator
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

variable (w : Weight N) (cut : Lattice N)

def sea (t : ℝ) (U : Links N) :=
  w.density U * (gluinoIntegral cut (fermionLinks U) t 0).re

theorem sea_cast (t : ℝ) (U : Links N) :
    (sea w cut t U : ℂ) = w.density U * gluinoIntegral cut (fermionLinks U) t 0 := by
  by_cases e : w.density U = 0
  · simp [sea,e]
  rw [sea, Complex.ofReal_mul, Complex.conj_eq_iff_re.mp
    (gluino_real cut _ (w.regular U e) t)]

theorem sea_integrable (t : ℝ) : Integrable (sea w cut t) (gaugeMeasure (N*2)) := by
  apply (functional_integrable w cut t 0 (fun _ => 1) continuous_const).re.congr
  apply ae_of_all
  intro U
  simpa using congrArg Complex.re (sea_cast w cut t U).symm

theorem sea_nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (U : Links N) :
    0 ≤ sea w cut t U := by
  by_cases e : w.density U = 0
  · simp [sea,e]
  apply mul_nonneg (w.nonneg U)
  rcases ht.eq_or_lt with rfl | hp
  · exact (Complex.le_def.mp (gluino_nonneg cut _ (w.regular U e))).1
  exact (Complex.lt_def.mp (gluino_pos cut _ (w.regular U e) hp hu)).1.le

def partition (t : ℝ) : ℝ :=
  ∫ U, sea w cut t U ∂gaugeMeasure (N*2)

theorem partition_cast (t : ℝ) :
    (partition w cut t : ℂ) = functional w cut t 0 (fun _ => 1) := by
  rw [partition, functional,← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all _ fun U => by simpa only [mul_one] using sea_cast w cut t U)

theorem partition_pos : 0 < partition w cut 0 := by
  have e := (finite_functional cut w).2.2.2.1
  rw [← partition_cast] at e
  exact (Complex.lt_def.mp e).1

theorem partition_nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ partition w cut t :=
  integral_nonneg (sea_nonneg w cut ht hu)

end
end TargetThinPressure

#print axioms TargetThinPressure.sea
#print axioms TargetThinPressure.sea_cast
#print axioms TargetThinPressure.sea_integrable
#print axioms TargetThinPressure.sea_nonneg
#print axioms TargetThinPressure.partition
#print axioms TargetThinPressure.partition_cast
#print axioms TargetThinPressure.partition_pos
#print axioms TargetThinPressure.partition_nonneg
