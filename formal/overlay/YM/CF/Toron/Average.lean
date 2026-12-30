import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Chebyshev

/-!
# Two independent copies of a unit vector are not close to orthogonal on average

Let `v` and `v'` be independent copies of a random vector in `ℂ^d` of fixed length.
Then the average of `|⟨v,v'⟩|²` is at least `‖v‖⁴/d`. The weight `h` may be any bounded
nonnegative function. This gives the lower bound for the Wilson line in
`Toron/Holonomy.lean`, where the two copies are the two halves of a line that closes
through a reflection plane.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open MeasureTheory Finset
open scoped BigOperators ComplexConjugate

variable {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- The overlap of two vectors with complex entries. -/
def overlap (v w : ι → ℂ) : ℂ := ∑ i, v i*conj (w i)

lemma overlap_sq (v w : ι → ℂ) :
    (overlap v w)*conj (overlap v w)=∑ p : ι×ι, (v p.1*conj (v p.2))*conj (w p.1*conj (w p.2)) := by
  unfold overlap
  rw [map_sum,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul,Complex.conj_conj]; ring

variable {μ} {h : Y → ℝ} {v : Y → ι → ℂ} {c b : ℝ}

/-- `h` is a bounded weight and `v` a measurable vector of constant length `√c`. -/
structure Sample (μ : Measure Y) (h : Y → ℝ) (v : Y → ι → ℂ) (c b : ℝ) : Prop where
  weight : AEStronglyMeasurable h μ
  bound : ∀ y, |h y| ≤ b
  entry : ∀ i, AEStronglyMeasurable (fun y ↦ v y i) μ
  length : ∀ y, ∑ i, ‖v y i‖^2=c

namespace Sample
variable (S : Sample μ h v c b)
include S

lemma entry_le (y : Y) (i : ι) : ‖v y i‖^2 ≤ c :=
  (S.length y) ▸ single_le_sum (f:=fun i ↦ ‖v y i‖^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)

/-- The weighted second moments of the entries. -/
lemma moment_integrable (p : ι×ι) :
    Integrable (fun y ↦ (h y:ℂ)*(v y p.1*conj (v y p.2))) μ := by
  refine Integrable.of_bound ((Complex.continuous_ofReal.comp_aestronglyMeasurable S.weight).mul
    ((S.entry _).mul (Complex.continuous_conj.comp_aestronglyMeasurable (S.entry _)))) (b*c)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have h1 := S.entry_le y p.1; have h2 := S.entry_le y p.2
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,RCLike.norm_conj]
  have hb : 0 ≤ b := (abs_nonneg _).trans (S.bound y)
  refine mul_le_mul (S.bound y) ?_ (by positivity) hb
  nlinarith [sq_nonneg (‖v y p.1‖-‖v y p.2‖)]

lemma weight_integrable : Integrable h μ :=
  Integrable.of_bound S.weight b (Filter.Eventually.of_forall S.bound)


theorem overlap_average :
    c^2*(∫ y, h y ∂μ)^2 ≤ (Fintype.card ι:ℝ)*
      ∫ y, ∫ z, h y*h z*‖overlap (v y) (v z)‖^2 ∂μ ∂μ := by
  let J (p : ι×ι) : ℂ := ∫ y, (h y:ℂ)*(v y p.1*conj (v y p.2)) ∂μ
  have hc (p : ι×ι) : ∫ z, (h z:ℂ)*conj (v z p.1*conj (v z p.2)) ∂μ=conj (J p) := by
    unfold J; rw [← integral_conj]; congr 1; funext z; simp only [map_mul,Complex.conj_ofReal]
  have hz (y : Y) : ∫ z, ((h y*h z*‖overlap (v y) (v z)‖^2:ℝ):ℂ) ∂μ=
      ∑ p : ι×ι, (h y:ℂ)*(v y p.1*conj (v y p.2))*conj (J p) := by
    have e (z : Y) : ((h y*h z*‖overlap (v y) (v z)‖^2:ℝ):ℂ)=
        ∑ p : ι×ι, (h y:ℂ)*(v y p.1*conj (v y p.2))*((h z:ℂ)*conj (v z p.1*conj (v z p.2))) := by
      push_cast
      rw [show ((‖overlap (v y) (v z)‖:ℂ))^2=overlap (v y) (v z)*conj (overlap (v y) (v z)) from
        (Complex.mul_conj' _).symm,overlap_sq,mul_sum]
      exact sum_congr rfl fun p _ ↦ by ring
    simp_rw [e]
    have hi (p : ι×ι) : Integrable (fun z ↦ (h z:ℂ)*conj (v z p.1*conj (v z p.2))) μ := by
      have := Complex.conjCLE.toContinuousLinearMap.integrable_comp (S.moment_integrable p)
      refine this.congr (Filter.Eventually.of_forall fun z ↦ ?_)
      simp [mul_comm]
    rw [integral_finsetSum _ fun p _ ↦ (hi p).const_mul _]
    exact sum_congr rfl fun p _ ↦ by rw [integral_const_mul,hc]
  have hd : ((∫ y, ∫ z, h y*h z*‖overlap (v y) (v z)‖^2 ∂μ ∂μ:ℝ):ℂ)=∑ p, J p*conj (J p) := by
    rw [← integral_complex_ofReal]; simp_rw [← integral_complex_ofReal,hz]
    rw [integral_finsetSum _ fun p _ ↦ (S.moment_integrable p).mul_const _]
    exact sum_congr rfl fun p _ ↦ by rw [integral_mul_const]
  have hr : (∫ y, ∫ z, h y*h z*‖overlap (v y) (v z)‖^2 ∂μ ∂μ)=∑ p, ‖J p‖^2 := by
    apply Complex.ofReal_injective; rw [hd]; push_cast
    exact sum_congr rfl fun p _ ↦ Complex.mul_conj' _
  have ht : ∑ i, J (i,i)=((c*∫ y, h y ∂μ:ℝ):ℂ) := by
    unfold J; rw [← integral_finsetSum _ fun i _ ↦ S.moment_integrable (i,i)]
    rw [← integral_const_mul,← integral_complex_ofReal]; congr 1; funext y
    rw [← mul_sum]; simp_rw [Complex.mul_conj']
    rw [← S.length y]; push_cast; ring
  rw [hr,← mul_pow]
  calc (c*∫ y, h y ∂μ)^2=‖∑ i, J (i,i)‖^2 := by rw [ht,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    _ ≤ (∑ i, ‖J (i,i)‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Fintype.card ι:ℝ)*∑ i, ‖J (i,i)‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun i _ ↦ single_le_sum (f:=fun j ↦ ‖J (i,j)‖^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
end Sample
end YM.CF.Toron
end
