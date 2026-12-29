import CommonAlphabet
import SingleStep

/-!
# Stabilization against fixed and smaller tests

The smaller test may depend on the full tuple. Only the one-sided
eventual radius bound enters.
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {n : I → ℕ} {B r : I → ℝ} {S : Set (I → Test)}

theorem fixed_slide (h : Inputs T p R g) (q : Row) (move : Tendsto n f atTop) :
    Stabilizes T f (fixed I) (diffRow T g q n) := by
  obtain ⟨τ, _, act⟩ := h.localize
  rintro V _ ⟨u, hu, rfl⟩
  obtain ⟨ρ, inside⟩ := compact_inside u hu
  filter_upwards [(h.schedule.grow.comp move).eventually (eventually_gt_atTop (2 * ρ + τ))]
    with i hi
  exact act q (n i) V u ρ hu inside hi

theorem pool_slide (h : Inputs T p R g) (q : Row) (move : Tendsto n f atTop) :
    Stabilizes T f (pool f R g n) (diffRow T g q n) := by
  rintro V u (hu|⟨m, lt, rfl⟩)
  · exact fixed_slide h q move V u hu
  obtain ⟨τ, ht, act⟩ := h.localize
  obtain ⟨C, hc, bound⟩ := h.inside
  filter_upwards [prev_gap h.schedule move (2*C + τ), lt] with i hi hlt
  apply act q (n i) V (g (m i)) _ (h.support _) (bound _)
  have pos : 0 ≤ previous R (n i) := zero_le_one.trans (h.schedule.one _)
  nlinarith [mul_nonneg ht pos, mul_le_mul_of_nonneg_left hlt hc]

#print axioms LocalCharge.fixed_slide
#print axioms LocalCharge.pool_slide
end LocalCharge
