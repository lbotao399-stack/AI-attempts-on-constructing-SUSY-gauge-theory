import ChargeLimit.MatchUniform
import ChargeLimit.MatchRoot

/-! One normalized constant controls both sectors and every probe magnitude. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

open Gibbs (m m_pos)
open Fluctuation (shift signedShift rateShift signedRateShift gaugeForm signedForm pf)
open Laplace.Probe (extent m_one length_le)
open Chart.Coordinates (total_small total_nonneg)
open ComplexLink (length_norm length_scale length_sq length_nonneg)
variable {N : ℕ+} {β r R δ a s t u C K B : ℝ} {c : SU2 → ℝ} {A : Tree.Links N}


variable {D : ℝ}
def cost (K C B D : ℝ) := 2*B + C + K + D

lemma cost_pos (hk : 0 < K) (hc : 0 < C) (hb : 0 < B) (hd : 0 < D) :
    0 < cost K C B D := by unfold cost; positivity

def gain (P u t : ℝ) (A : Tree.Links N) :=
  P * (u + |t| * ComplexLink.length A) * Forest.mass A

variable (h : Data β c A r K C B D) (hb : 1 ≤ β) (hu : balance N β < r)

include h hb hu in
theorem Data.zero :
    |drift β c A| ≤ cost K C B D * balance N β * Forest.mass A := by
  have h1 : B+C+K ≤ cost K C B D := by unfold cost; linarith [h.pair.b,h.extra]
  rw [← length_sq]
  exact (h.pair.zero (fitted hb hu)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 (balance_pos N hb).le) (sq_nonneg _))

include h hb hu in
theorem Data.probes (ht : t ≠ 0) (hr : |t| * ComplexLink.length A < r) :
    0 < pf (Tree.lift A t) ∧ 0 < Thermal.Signed.density β c (Tree.lift A t) ∧
    |gauge β c A t| ≤ gain (cost K C B D) (balance N β) t A ∧
    |signed β c A t| ≤ gain (cost K C B D) (balance N β) t A := by
  obtain ⟨hp,hq,_,hd⟩ := h.outer.bounds t ht hr
  have hs := h.pair.all (fitted hb hu) ht hr
  have h₁ : 2*B+C+K ≤ cost K C B D := le_add_of_nonneg_right h.extra.le
  have h₂ : D+C ≤ cost K C B D := by unfold cost; linarith [h.pair.b,h.pair.k]
  have h₃ := mul_nonneg (abs_nonneg t) (length_nonneg A)
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (balance_pos N hb).le) (sq_nonneg (ComplexLink.length A))
  have h₅ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ h₃) (sq_nonneg (ComplexLink.length A))
  have hn := mul_nonneg (mul_nonneg h.extra.le h₃) (sq_nonneg (ComplexLink.length A))
  refine ⟨hp,hq,?_⟩
  rw [gain,← length_sq]
  rw [abs_le] at hd hs
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h₄,h₅,hd,hs,hn]

end ChargeLimit.Saddle.Matching
