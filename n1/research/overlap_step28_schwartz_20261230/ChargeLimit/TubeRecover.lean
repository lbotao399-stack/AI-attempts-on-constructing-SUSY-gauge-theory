import ChargeLimit.TubeTime
import ChargeLimit.PointKernel

/-! Full tube values by two one-variable Taylor reconstructions.
The first one varies times with real spatial coordinates. The second
one moves spatial arguments along their joint imaginary direction. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Ordered
variable {k : ℕ}

open Classical in
def clockScale (z : ComplexPoints k) := if h : z ∈ tube k then (times_scale h).choose else 1
open Classical in
def lineScale (z : ComplexPoints k) := if h : z ∈ tube k then (line_radius h).choose else 2

variable {z : ComplexPoints k}

lemma clockScale_spec (h : z ∈ tube k) :
    0 < clockScale z ∧ ∀ v, times z (chart (clockScale z) v) ∈ tube k := by
  simpa only [clockScale,dif_pos h] using (times_scale h).choose_spec

lemma lineScale_spec (h : z ∈ tube k) :
    1 < lineScale z ∧ ∀ v : ℂ, ‖v‖ < 1 → line z (lineScale z * v) ∈ tube k := by
  simpa only [lineScale,dif_pos h] using (line_radius h).choose_spec

def sampleDates (z : ComplexPoints k) (m : ℕ) := euclideanNode z (clockScale z) m
def spaceNode (z : ComplexPoints k) (n : ℕ) := line z ((lineScale z * node n : ℝ) : ℂ)

lemma separated_dates (h : z ∈ tube k) (hr : SpaceReal z) (m : ℕ) :
    sampleDates z m ∈ chamber k := by
  rw [chamber_iff,sampleDates,← at_euclidean hr]
  exact (clockScale_spec h).2 _

lemma spaceNode_tube (h : z ∈ tube k) (n : ℕ) : spaceNode z n ∈ tube k := by
  rw [spaceNode,ofReal_mul]
  exact (lineScale_spec h).2 _ (by
    rw [norm_real,Real.norm_eq_abs,abs_of_pos (node_pos n)]
    exact node_lt n)

def withTimes (E : Points k → ℂ) (z : ComplexPoints k) :=
  read (fun n => E (sampleDates z n)) (endpoint (clockScale z))

def throughTube (E : Points k → ℂ) (z : ComplexPoints k) :=
  read (fun n => withTimes E (spaceNode z n)) (I / lineScale z)

variable {F : ComplexPoints k → ℂ} {E : Points k → ℂ}
  (hF : DifferentiableOn ℂ F (tube k)) (he : ∀ x ∈ chamber k, E x = F (euclidean x))
include hF he

theorem times_read (h : z ∈ tube k) (hr : SpaceReal z) :
    Recovers (fun n => E (sampleDates z n)) (endpoint (clockScale z)) (F z) := by
  obtain ⟨hp,ht⟩ := clockScale_spec h
  have hd := hF.comp ((times_diff z).comp_differentiableOn (chart_diff (clockScale z)))
    (fun v _ => ht v)
  have hu := disk_read hd (endpoint_lt hp)
  have ha (n) : E (sampleDates z n) = F (times z (chart (clockScale z) (node n))) := by
    rw [he _ (separated_dates h hr n),at_euclidean hr]
    rfl
  simpa only [Function.comp_apply,chart_endpoint hp,times_end,ha] using hu

theorem space_read (h : z ∈ tube k) :
    Recovers (fun n => withTimes E (spaceNode z n)) (I / lineScale z) (F z) := by
  obtain ⟨hr,ht⟩ := lineScale_spec h
  have hp : 0 < lineScale z := zero_lt_one.trans hr
  have hn : (lineScale z:ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  have hrL : Differentiable ℂ (fun v : ℂ => lineScale z * v) := by fun_prop
  have hd : DifferentiableOn ℂ (fun v => F (line z (lineScale z * v))) (Metric.ball 0 1) :=
    hF.comp ((line_diff z).comp hrL
      |>.differentiableOn) (fun v hv => ht v (by simpa using hv))
  have hm : ‖I / lineScale z‖ < 1 := by
    rw [norm_div,norm_I,norm_real,Real.norm_eq_abs,abs_of_pos hp]
    exact (div_lt_one hp).mpr hr
  have hu := disk_read hd hm
  have ha (n) : withTimes E (spaceNode z n) = F (line z (lineScale z * node n)) := by
    rw [withTimes,(times_read hF he (spaceNode_tube h n) (line_real _ _)).eq,
      spaceNode,ofReal_mul]
  simpa only [mul_div_cancel₀ _ hn,line_end,ha] using hu

theorem throughTube_eq (h : z ∈ tube k) : throughTube E z = F z := (space_read hF he h).eq

end ChargeLimit.Ordered
