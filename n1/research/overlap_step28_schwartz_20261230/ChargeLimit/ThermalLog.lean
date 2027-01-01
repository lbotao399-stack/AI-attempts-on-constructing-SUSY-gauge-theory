import ChargeLimit.ThermalUpper

/-! A two-parameter logarithmic estimate independent of any relation between inverse temperature and amplitude. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Expansion
variable (D : Expansion N c)

theorem positive (hc : IsCutoff c) : ∀ᶠ p in both, 0 < D.relative p.1 p.2 :=
  (D.lower hc one_pos).mono (fun _ h => (Real.exp_pos _).trans_le h)

theorem log_bound (hc : IsCutoff c) (hε : 0 < ε) :
    ∀ᶠ p in both, |Real.log (D.relative p.1 p.2)| ≤ 4*ε * size p.1 p.2 := by
  filter_upwards [pos,D.lower hc hε,D.upper hc hε,D.positive hc] with p hb h1 h2 hp
  have h := Real.log_le_log (Real.exp_pos _) h1
  have k := Real.log_le_log hp h2
  rw [Real.log_exp] at h k
  rw [abs_le]
  constructor <;> linarith only [h,k,mul_nonneg hε.le (size_nn hb p.2)]

theorem negligible (hc : IsCutoff c) :
    Tendsto (fun p : ℝ × ℝ => Real.log (D.relative p.1 p.2) / size p.1 p.2) both (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [pos,D.log_bound hc (show 0 < δ/5 by positivity)] with p hb he
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (size_nn hb p.2)]
  rcases (size_nn hb p.2).eq_or_lt with hz|hz
  · rwa [← hz,div_zero]
  rw [div_lt_iff₀ hz]
  linarith only [he,mul_pos hδ hz]

variable {P : ℝ → GaugeField N}

def Represents (P : ℝ → GaugeField N) (κ : ℝ) :=
  ∀ β t, D.relative β t = Real.exp (κ * size β t) * partition β c (P t) /
    partition β c (1 : GaugeField N)

theorem logarithm (hc : IsCutoff c) (hr : D.Represents P κ) (β t : ℝ)
    (ha : Laplace.Available c (P t)) :
    Real.log (D.relative β t) =
      κ * size β t + Real.log (partition β c (P t)) -
        Real.log (partition β c (1 : GaugeField N)) := by
  have hp := ha.partition_pos hc β
  rw [hr,Real.log_div (mul_pos (Real.exp_pos _) hp).ne' (Laplace.positive β hc N).ne',
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]

theorem convert_rate (hc : IsCutoff c) (hr : D.Represents P κ) (hb : 0 < β)
    (ht : t ≠ 0) (ha : Laplace.Available c (P t)) :
    rate β c (P t) / t^2 = 4 * (κ - Real.log (D.relative β t) / size β t) := by
  rw [D.logarithm hc hr β t ha,Laplace.rate_eq hc ha,Laplace.free,Laplace.free,size]
  field_simp
  ring

theorem joint (hc : IsCutoff c) (hr : D.Represents P κ) (hP : Tendsto P (𝓝 0) (𝓝 1)) :
    Tendsto (fun p : ℝ × ℝ => rate p.1 c (P p.2) / p.2^2) punctured (𝓝 (4*κ)) := by
  have he := ((D.negligible hc).const_sub κ).const_mul 4
  rw [sub_zero] at he
  apply (he.mono_left puncture).congr'
  have ha := small.eventually (hP.eventually (Laplace.near_one hc N))
  have ht : ∀ᶠ p in punctured, p.2 ≠ 0 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [pos.filter_mono puncture,ha.filter_mono puncture,ht] with p hb h ht'
  exact (D.convert_rate hc hr hb ht' h.1).symm

end Expansion

end ChargeLimit.Thermal
