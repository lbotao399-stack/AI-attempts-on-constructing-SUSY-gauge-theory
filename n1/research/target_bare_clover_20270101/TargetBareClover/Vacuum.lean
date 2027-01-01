import Paper.Step03
import TargetBareClover.OnLattice

/-! The real density of the original massless functional. It stays strictly positive on a neighbourhood of the free field. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open MeasureTheory Filter
open scoped Topology ComplexOrder
variable {n : ℕ+} (w : Weight n) (cut : Lattice n)

def density (U : GaugeField (n*2)) : ℝ :=
  w.density U * (gluinoIntegral cut (fermionLinks U) 0 0).re

theorem density_nn (U : GaugeField (n*2)) : 0 ≤ density w cut U := by
  by_cases e : w.density U = 0
  · simp [density,e]
  exact mul_nonneg (w.nonneg U)
    (Complex.le_def.mp (gluino_nonneg cut (fermionLinks U) (w.regular U e))).1

theorem density_cast (U : GaugeField (n*2)) :
    (density w cut U : ℂ) = w.density U * gluinoIntegral cut (fermionLinks U) 0 0 := by
  by_cases e : w.density U = 0
  · simp [density,e]
  rw [density,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp
    (gluino_real cut (fermionLinks U) (w.regular U e) 0)]

theorem near_free : ∀ᶠ U in 𝓝 (trivialField (n*2)), 0 < density w cut U := by
  have o : IsOpen {U | 0 < w.density U} := isOpen_lt continuous_const w.continuous
  have s : {U | 0 < w.density U} ⊆ {U | Regular (fermionLinks U)} :=
    fun U h => w.regular U (ne_of_gt h)
  have k : ContinuousAt (fun U : GaugeField (n*2) =>
        (gluinoIntegral cut (fermionLinks U) 0 0).re) (trivialField (n*2)) :=
    Complex.continuous_re.continuousAt.comp
      (((integral_continuous cut 0 0).comp links_continuous.continuousOn fun _ h => h).continuousAt
        (Filter.mem_of_superset (o.mem_nhds w.free) s))
  have p : 0 < (gluinoIntegral cut (fermionLinks (trivialField (n*2))) 0 0).re := by
    rw [links_trivial]
    exact (Complex.lt_def.mp (gluino_free (N:=n) cut)).1
  filter_upwards [k.eventually (lt_mem_nhds p),o.mem_nhds w.free] with U h₁ h₂
  exact mul_pos h₂ h₁

theorem against (f : GaugeField (n*2) → ℝ) (h : Continuous f) :
    Integrable (fun U => density w cut U * f U) (gaugeMeasure (n*2)) ∧
    functional w cut 0 0 (fun U => f U) =
      ((∫ U, density w cut U * f U ∂gaugeMeasure (n*2) : ℝ) : ℂ) := by
  have e (U : GaugeField (n*2)) :
      (w.density U : ℂ) * f U * gluinoIntegral cut (fermionLinks U) 0 0 =
        ((density w cut U * f U : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,density_cast,mul_right_comm]
  constructor
  · apply (functional_integrable w cut 0 0 (fun U => f U)
      (Complex.continuous_ofReal.comp h)).re.congr
    apply ae_of_all
    intro U
    exact congrArg Complex.re (e U)
  · unfold functional
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ e)

end
end TargetBareClover

#print axioms TargetBareClover.density
#print axioms TargetBareClover.density_nn
#print axioms TargetBareClover.density_cast
#print axioms TargetBareClover.near_free
#print axioms TargetBareClover.against
