import ChargeLimit.GibbsCompare

/-! The integrated cost and the peak cost differ by O(number of free links / β), uniformly over the stipulated real group neighborhood. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {hc : IsCutoff c} {t K ε : ℝ}
  (D : Common β ε t K r hc) (H : Estimate β t K r hc V G)

include D

theorem rate_bound (h : linkSq chord V < ε) :
    |Laplace.rate β c V - Optimum.profile β hc V| ≤ 8*K*(m N:ℝ)/β := by
  obtain ⟨G,hG⟩ := D.applies h
  obtain ⟨F,hF⟩ := D.unit N
  have hl := abs_le.mp (log_estimate D hF)
  have hu := abs_le.mp (log_estimate D hG)
  have hj :
      |(Real.log (TreeHaar.density β c (1:GaugeField N)) - Real.log (TreeHaar.density β c V)) -
       (Real.log (peak β hc (1:GaugeField N)) - Real.log (peak β hc V))| ≤
       2*K*(m N:ℝ) := by rw [abs_le]; constructor <;> linarith
  have hb : 0 < 4/β := div_pos (by norm_num) D.positive
  rw [D.peak_unit,peak] at hj
  rw [Laplace.rate,Optimum.profile,← mul_sub,abs_mul,abs_of_pos hb]
  exact (mul_le_mul_of_nonneg_left hj hb.le).trans (le_of_eq (by ring))

omit D in
lemma m_pos (N : ℕ+) : 0 < (m N:ℝ) := by
  rw [m,TreeHaar.card_free]
  positivity

theorem per_link (h : linkSq chord V < ε) :
    |(Laplace.rate β c V - Optimum.profile β hc V) / (m N:ℝ)| ≤ 8*K/β := by
  rw [abs_div,abs_of_pos (m_pos N),div_le_iff₀ (m_pos N)]
  exact (rate_bound D h).trans (le_of_eq (by ring))

end ChargeLimit.Gibbs
