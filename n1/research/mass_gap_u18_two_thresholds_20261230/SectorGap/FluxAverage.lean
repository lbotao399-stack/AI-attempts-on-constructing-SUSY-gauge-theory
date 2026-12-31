import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import SectorGap.FluxFlow

/-!
# Averaging the balance against two positive-time profiles

One joint law is used at all nine pairs of dilations. The law need not
be a product and its two marginals can differ.
-/

noncomputable section
open Set MeasureTheory
namespace SectorGap.FluxTest

abbrev Square := ↥(Icc (1 : ℝ) 2) × ↥(Icc (1 : ℝ) 2)
abbrev Profile := ContinuousMap Square ℝ

structure Mean where
  avg : Profile →ₗ[ℝ] ℝ
  one : avg 1 = 1
  mono : ∀ u v, (∀ z, u z ≤ v z) → avg u ≤ avg v

namespace Mean

variable (μ : Measure Square) [IsProbabilityMeasure μ]

theorem integrable (u : Profile) : Integrable u μ := by
  obtain ⟨B,h⟩ := (isCompact_range u.continuous).isBounded.exists_norm_le
  exact (integrable_const B).mono' u.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => h _ (Set.mem_range_self x))

def ofProbability : Mean where
  avg :=
    { toFun := fun u => ∫ x, u x ∂μ
      map_add' := fun u v => integral_add (integrable μ u) (integrable μ v)
      map_smul' := fun r u => integral_const_mul r u }
  one := by
    change (∫ _ : Square, (1 : ℝ) ∂μ) = 1
    simp
  mono := fun u v h => integral_mono (integrable μ u) (integrable μ v) h

variable (I : Mean)

theorem price {u v : Profile} {b : ℝ} (h : ∀ z, |u z - v z| ≤ b) :
    |I.avg u - I.avg v| ≤ b := by
  have lo := I.mono ((-b) • (1 : Profile)) (u-v) (fun z => by
    simpa [smul_eq_mul] using (abs_le.mp (h z)).1)
  have hi := I.mono (u-v) (b • (1 : Profile)) (fun z => by
    simpa [smul_eq_mul] using (abs_le.mp (h z)).2)
  rw [abs_le]
  simp only [map_smul, I.one, smul_eq_mul, mul_one, map_sub] at lo hi
  exact ⟨lo,hi⟩

/-- No symmetry of the joint law is needed at the mixed moment. -/
theorem average (x y : Profile) (f b c : ℝ) (j k : Fin 3) :
    let t := step j • x + step k • y
    I.avg (f • (1 : Profile) + b • t + c • t ^ 2) =
      quad f (b * I.avg x) (b * I.avg y)
        (c * I.avg (x ^ 2)) (2 * c * I.avg (x * y)) (c * I.avg (y ^ 2)) j k := by
  have eq : (step j • x + step k • y) ^ 2 =
      step j ^ 2 • x ^ 2 + (2 * step j * step k) • (x * y) + step k ^ 2 • y ^ 2 := by
    ext z
    simp [smul_eq_mul]
    ring
  dsimp only
  rw [eq]
  simp only [map_add, map_smul, smul_eq_mul, I.one, quad]
  ring

end Mean

def left (n : ℝ) : Profile :=
  ⟨fun z => z.1.val / n ^ 4, by fun_prop⟩

def right (n : ℝ) : Profile :=
  ⟨fun z => z.2.val / n ^ 4, by fun_prop⟩

def lag (n : ℝ) (j k : Fin 3) : Profile :=
  step j • left n + step k • right n

theorem step_range (j : Fin 3) : step j ∈ Icc (1 : ℝ) 3 := by
  fin_cases j <;> norm_num [step]

theorem lag_range {n : ℝ} (hn : 2 ≤ n) (j k : Fin 3) (z : Square) :
    lag n j k z ∈ Icc (1 / n ^ 4) (12 / n ^ 4) := by
  have u (j : Fin 3) (x : ↥(Icc (1 : ℝ) 2)) : step j * x.val ∈ Icc (1 : ℝ) 6 := by
    obtain ⟨a,b⟩ := step_range j
    obtain ⟨c,d⟩ := x.property
    constructor
    · simpa using mul_le_mul a c zero_le_one (zero_le_one.trans a)
    · exact (mul_le_mul b d (zero_le_one.trans c) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨a,b⟩ := u j z.1
  obtain ⟨c,d⟩ := u k z.2
  have e : lag n j k z = (step j * z.1.val + step k * z.2.val) / n ^ 4 := by
    simp [lag, left, right, smul_eq_mul, add_div, mul_div_assoc]
  rw [e]
  have h : 0 ≤ n ^ 4 := by positivity
  exact ⟨div_le_div_of_nonneg_right (by linarith) h, div_le_div_of_nonneg_right (by linarith) h⟩

namespace Flow
variable {n C f : ℝ} (Z : Flow n C f)

def sample (j k : Fin 3) : Profile where
  toFun z := Z.A (lag n j k z)
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨l,h⟩ := lag_range Z.large j k z
    exact (Z.conservation _ ⟨l,h.trans (upper_time Z.large)⟩).continuousAt.comp
      (lag n j k).continuous.continuousAt

/-- The difference between a physical reading and its smeared model
is explicit and can include a cutoff error and a period error. -/
theorem balance (I : Mean) {M : Table} {d : ℝ}
    (fit : ∀ j k, |M j k - I.avg (Z.sample j k)| ≤ d) :
    Balance M f (d + 1730 * (C / n)) := by
  let x := left n
  let y := right n
  let b := Z.far.h 0
  let c := Z.far.k 0 / 2
  refine ⟨b * I.avg x,b * I.avg y,c * I.avg (x^2),2 * c * I.avg (x*y),c * I.avg (y^2),
    fun j k => ?_⟩
  have e := I.average x y f b c j k
  dsimp only at e
  rw [← e]
  refine (abs_sub_le _ (I.avg (Z.sample j k)) _).trans (add_le_add (fit j k) (I.price ?_))
  intro z
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.pow_apply,
    ContinuousMap.one_apply,smul_eq_mul,mul_one]
  exact Z.estimate (lag_range Z.large j k z)

end Flow

end SectorGap.FluxTest

#print axioms SectorGap.FluxTest.Mean.integrable
#print axioms SectorGap.FluxTest.Mean.price
#print axioms SectorGap.FluxTest.Mean.average
#print axioms SectorGap.FluxTest.step_range
#print axioms SectorGap.FluxTest.lag_range
#print axioms SectorGap.FluxTest.Flow.balance
