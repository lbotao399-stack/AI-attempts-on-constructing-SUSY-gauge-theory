import ChargeLimit.PeriodGram
import ChargeLimit.GapMeasured

/-! Iterated finite differences give the exact calculus of the
limiting entries. The period threshold may depend on the increment.
No differentiation at a finite period is required. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace ChargeLimit.Heat.Period
open VacuumSign

variable {X E : Type} [PseudoMetricSpace E] {l : Filter X}
variable {F : ℕ → X → E} {f : X → E} {d : ℕ → E} {z : E}

def Approaches (l : Filter X) (F : ℕ → X → E) (d : ℕ → E) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, ∀ᶠ n in atTop, dist (F n x) (d n) < ε

theorem approaches_iff (a : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (b : Tendsto d atTop (𝓝 z)) : Approaches l F d ↔ Tendsto f l (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε he
    filter_upwards [h (ε/2) (by positivity)] with x hx
    exact (le_of_tendsto ((a x).dist b) (hx.mono fun _ hn => hn.le)).trans_lt (half_lt_self he)
  intro h ε he
  filter_upwards [h ε he] with x hx
  exact ((a x).dist b).eventually (gt_mem_nhds hx)

def SlopeTest (F : ℕ → ℝ → ℂ) (x : ℝ) (d : ℕ → ℂ) :=
  Approaches (𝓝[≠] (0:ℝ)) (fun n h => h⁻¹ • (F n (x+h) - F n x)) d

theorem slope_iff {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ} {d : ℕ → ℂ} {z : ℂ} {x : ℝ}
    (a : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) (b : Tendsto d atTop (𝓝 z)) :
    SlopeTest F x d ↔ HasDerivAt f z x := by
  rw [SlopeTest,hasDerivAt_iff_tendsto_slope_zero]
  exact approaches_iff (fun h => ((a (x+h)).sub (a x)).const_smul h⁻¹) b

variable {p q : ℕ → ℂ} {a b : ℂ}

theorem match_iff (ha : Tendsto p atTop (𝓝 a)) (hb : Tendsto q atTop (𝓝 b)) :
    Tendsto (fun n => p n - q n) atTop (𝓝 0) ↔ a = b := by
  exact ⟨fun h => sub_eq_zero.mp (tendsto_nhds_unique (ha.sub hb) h),
    fun h => (sub_eq_zero.mpr h) ▸ ha.sub hb⟩

lemma upper_iff {p : ℕ → ℝ} {a b : ℝ} (h : Tendsto p atTop (𝓝 a)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, p n < b + ε) ↔ a ≤ b := by
  constructor
  · intro ht
    exact le_of_forall_pos_le_add fun ε he =>
      le_of_tendsto h ((ht ε he).mono fun _ hn => hn.le)
  intro ht ε he
  exact h.eventually (gt_mem_nhds (ht.trans_lt (lt_add_of_pos_right _ he)))

end ChargeLimit.Heat.Period
