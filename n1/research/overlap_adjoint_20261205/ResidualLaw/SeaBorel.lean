import ResidualLaw.SeaProbability
import XuGap.BorelTotal

/-! Borel representatives of the massive inverse and the ordered
contraction. The original spectrum is empty off the gauge support.
No selection of eigenvectors is made. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix BigOperators ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n
variable {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def sea_mass_extension (t : ℝ) (U : r.gaugeConfig) : Op r.geometry.n :=
  (t:ℂ) • 1 + ((1-t:ℝ):ℂ) • overlapExt r U

def sea_K_extension (t : ℝ) (U : r.gaugeConfig) : Op r.geometry.n :=
  (1 - overlapExt r U) * (sea_mass_extension r t U)⁻¹

theorem sea_K_active (t : ℝ) (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) :
    sea_K_extension r t U = sea_K U t := by
  rw [sea_K_extension,sea_mass_extension,overlapExt_actual r U h]
  rfl

theorem sea_K_borel (t : ℝ) (i j : r.slots) :
    Measurable (fun U => sea_K_extension r t U i j) := by
  have d : Continuous (sea_mass_extension r t) :=
    continuous_const.add (continuous_const.smul (overlapExt_continuous r))
  have e : Continuous (fun U => (1 : Op r.geometry.n) - overlapExt r U) :=
    continuous_const.sub (overlapExt_continuous r)
  simp only [sea_K_extension,Matrix.mul_apply,Matrix.inv_def,Ring.inverse_eq_inv,
    Matrix.smul_apply,smul_eq_mul]
  exact Finset.measurable_sum _ fun k _ =>
    (e.matrix_elem i k).measurable.mul (d.matrix_det.measurable.inv.mul
      (d.matrix_adjugate.matrix_elem k j).measurable)

theorem sea_vec_borel {x : SourceRow r} (hx : Measurable x)
    {A : r.gaugeConfig → Op r.geometry.n} (ha : ∀ i j, Measurable (fun U => A U i j)) :
    Measurable (fun U => x U ᵥ* A U) := by
  refine measurable_pi_lambda _ fun i => ?_
  exact Finset.measurable_sum Finset.univ fun j _ =>
    (measurable_pi_iff.mp hx j).mul (ha j i)

theorem sea_borel_power {x : SourceRow r} (hx : Measurable x) :
    Measurable (fun U => rowPower (x U)) :=
  Finset.measurable_sum Finset.univ fun i _ =>
    Complex.continuous_normSq.measurable.comp (measurable_pi_iff.mp hx i)

theorem sea_borel_dot {x y : SourceRow r} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun U => x U ⬝ᵥ y U) :=
  Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_pi_iff.mp hx i).mul (measurable_pi_iff.mp hy i)

def sea_at_extension (t : ℝ) (x y : SourceRow r) (U : r.gaugeConfig) (s : ℝ) : ℂ :=
  (((x U ᵥ* bAtom r U s) ᵥ* sea_K_extension r t U) ᵥ* (-charge)) ⬝ᵥ y U

theorem sea_at_active (t : ℝ) (x y : SourceRow r) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) (s : ℝ) :
    sea_at_extension r t x y U s = sea_at U t s (x U) (y U) := by
  rw [sea_at_extension,bAtom_eq r h,sea_K_active r t U h,Matrix.vecMul_vecMul,
    Matrix.vecMul_vecMul,sea_at,mul_assoc]

theorem sea_at_borel (t : ℝ) {x y : SourceRow r} (hx : Measurable x) (hy : Measurable y)
    {s : r.gaugeConfig → ℝ} (hs : Measurable s) :
    Measurable (fun U => sea_at_extension r t x y U (s U)) :=
  sea_borel_dot r (sea_vec_borel r (sea_vec_borel r
    (sea_vec_borel r hx (bAtom_entry r hs)) (sea_K_borel r t)) (fun _ _ => measurable_const)) hy

def sea_total (t : ℝ) (x y : SourceRow r) (U : r.gaugeConfig) : ℝ :=
  ∑ s ∈ heights r U, ‖sea_at U t s (x U) (y U)‖

theorem sea_total_borel (t : ℝ) {x y : SourceRow r} (hx : Measurable x) (hy : Measurable y) :
    Measurable (sea_total r t x y) := by
  have e : sea_total r t x y = fun U =>
      ∑ s ∈ heights r U, ‖sea_at_extension r t x y U s‖ := by
    funext U
    exact Finset.sum_congr rfl fun s hs =>
      (congrArg norm (sea_at_active r t x y U ((mem_heights r s).mp hs).1 s)).symm
  rw [e]
  exact measurable_height_sum r (F := fun U s => ‖sea_at_extension r t x y U s‖)
    fun _ hs => (sea_at_borel r t hx hy hs).norm

#print axioms XuGap.sea_mass_extension
#print axioms XuGap.sea_K_extension
#print axioms XuGap.sea_K_active
#print axioms XuGap.sea_K_borel
#print axioms XuGap.sea_vec_borel
#print axioms XuGap.sea_borel_power
#print axioms XuGap.sea_borel_dot
#print axioms XuGap.sea_at_extension
#print axioms XuGap.sea_at_active
#print axioms XuGap.sea_at_borel
#print axioms XuGap.sea_total
#print axioms XuGap.sea_total_borel
end XuGap
