import ChargeLimit.MatchInput

/-! The crossover probe controls the actual zero-probe value. Taking the auxiliary length down to the true one includes the zero direction. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

variable {F : ℝ → ℝ} {m L e u r K C B t d R : ℝ}


namespace Pair

variable (h : Pair F d m L e r K C B) (s : Scale m e r u)
include h s

lemma tested (hR : L < R) : |d| ≤ (B+C)*u*L^2 + K*u*R^2 := by
  have hr := h.length.trans_lt hR
  have hm := zero_lt_one.trans_le h.volume
  have hp := s.pos
  let t := u / (m^3 * R)
  have ht : 0 < t := by unfold t; positivity
  have he : m^3 * (|t| * R) = u := by
    rw [abs_of_pos ht]
    unfold t
    field_simp
  have hu := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hR.le (abs_nonneg t)) (pow_pos hm 3).le).trans_eq he
  have hv := reduce_near h s ht.ne' hu
  have hh := h.far t ht.ne' (reduce s h.length h.volume hu).2
  have hz := reduce_cost s h.volume ht.ne' he.ge h.k.le
  have ha : |t| * L ≤ u := (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) h.length)
    (one_le_pow₀ h.volume)).trans hu
  have hj := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h.c.le) (sq_nonneg L)
  rw [abs_le] at hv hh ⊢
  constructor <;> linarith only [hv,hh,hz,hj]

theorem zero : |d| ≤ (B+C+K)*u*L^2 := by
  have hf : Continuous (fun R => (B+C)*u*L^2 + K*u*R^2) := by fun_prop
  have he := (hf.continuousWithinAt (x:=L) (s:=Ioi L)).tendsto
  exact (ge_of_tendsto he (eventually_mem_nhdsWithin.mono (fun _ hR =>
    h.tested s hR))).trans_eq (by ring)

theorem all (ht : t ≠ 0) (hr : |t| * L < r) :
    |F t| ≤ (2*B+C+K)*u*L^2 + C*(|t| * L)*L^2 := by
  have hb := h.b
  have hc := h.c
  have hl := h.length
  have hp := s.pos
  rcases le_total (m^3 * (|t| * L)) u with h1|h1
  · have hz := h.zero s
    have ht' := reduce_near h s ht h1
    have hx : 0 ≤ C*(|t| * L)*L^2 := by positivity
    rw [abs_le] at hz ht' ⊢
    constructor <;> linarith only [hz,ht',hx]
  have hx : 0 ≤ (2*B+C)*u*L^2 := by positivity
  linarith only [h.far t ht hr,reduce_cost s h.volume ht h1 h.k.le,hx]

end Pair

end ChargeLimit.Saddle.Matching
