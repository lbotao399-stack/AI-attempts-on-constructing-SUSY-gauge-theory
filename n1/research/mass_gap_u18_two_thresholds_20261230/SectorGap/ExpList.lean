import SectorGap.ExpMoment

/-!
# Evaluating the finite-moment sums

Only the sign of the coupling enters the choice of the list of
moments. The remaining dependence on it is scalar arithmetic.
-/

noncomputable section
open MeasureTheory
namespace SectorGap.ExpCut

def orient (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem oriented (t : ℝ) : |t| * orient t = t := by
  unfold orient
  split
  · next h => rw [abs_of_nonneg h,mul_one]
  · next h => rw [abs_of_neg (not_le.mp h),mul_neg_one,neg_neg]

theorem term_shift (M t s : ℝ) (j : ℕ) :
    term (shift M t + t*s) j = term |t| j * (M + orient t * s)^j := by
  have h : shift M t + t*s = |t| * (M + orient t * s) := by
    rw [mul_add,← mul_assoc,oriented]
    rfl
  rw [h,term,term,mul_pow,div_mul_eq_mul_div]

namespace Tilt

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
  [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω}
  (D : Tilt Ω) {w : Ω → ℝ}

def entry (μ : Measure Ω) (w : Ω → ℝ) (j : ℕ) :=
  ∫ x, (D.M + orient D.t * D.S x)^j * w x ∂μ

def series (μ : Measure Ω) (w : Ω → ℝ) (r : ℝ) :=
  Real.exp (-shift D.M D.t) *
    ∑ j ∈ Finset.range (order D.M D.t r), term |D.t| j * D.entry μ w j

def discount (μ : Measure Ω) (w : Ω → ℝ) (r : ℝ) :=
  D.series μ w r - r * D.series μ (fun x => |w x|) r

theorem entry_integrable (iw : Integrable w μ) (j : ℕ) :
    Integrable (fun x => (D.M + orient D.t * D.S x)^j * w x) μ := by
  have c : Continuous (fun x => (D.M + orient D.t * D.S x)^j) :=
    (continuous_const.add (continuous_const.mul D.cont)).pow j
  apply iw.bdd_mul c.aestronglyMeasurable
  obtain ⟨B,b⟩ := (isCompact_range c).isBounded.exists_norm_le
  exact ⟨B,fun x => b _ (Set.mem_range_self x)⟩

theorem series_eq (iw : Integrable w μ) (r : ℝ) : D.series μ w r = D.moment μ w r := by
  let F (j : ℕ) := fun x => term |D.t| j * ((D.M + orient D.t * D.S x)^j * w x)
  have int (j : ℕ) : Integrable (F j) μ := (D.entry_integrable iw j).const_mul _
  have eq (j : ℕ) : term |D.t| j * D.entry μ w j = ∫ x, F j x ∂μ :=
    (integral_const_mul _ _).symm
  unfold series
  simp only [eq]
  rw [← integral_finset_sum _ (fun j _ => int j),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [poly,price,part,term_shift,Finset.sum_mul,mul_assoc,F]

theorem discount_eq (iw : Integrable w μ) (r : ℝ) : D.discount μ w r = D.lower μ w r := by
  rw [discount,lower,D.series_eq iw,D.series_eq iw.abs]

end Tilt
end SectorGap.ExpCut

#print axioms SectorGap.ExpCut.oriented
#print axioms SectorGap.ExpCut.term_shift
#print axioms SectorGap.ExpCut.Tilt.entry_integrable
#print axioms SectorGap.ExpCut.Tilt.series_eq
#print axioms SectorGap.ExpCut.Tilt.discount_eq
