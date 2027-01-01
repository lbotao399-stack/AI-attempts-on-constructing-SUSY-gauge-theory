import SlopeSelection.History

/-! The two indices are ordered: for each sufficiently late period
the cutoff threshold may depend on that period. No uniform-in-period
cutoff is selected in this estimate. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

def Vanishes (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∀ᶠ N in atTop, f i N ≤ ε

variable {w : Window} {Y : ℕ → ℕ → Sample w} {d K : ℕ}

def Chain (Y : ℕ → ℕ → Sample w) (d K : ℕ) : Prop :=
  ∀ i N, Moves (Y i (N+K)) (Y (i+d) N)

def Bad (Y : ℕ → ℕ → Sample w) (i N : ℕ) := loss w.l w.r (Y i N).g

theorem eventually_cheap (small : Vanishes (Bad Y)) (W : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, Cheap (Y i N) W ε := by
  let T := toll w.l w.r w.h w.K W
  have ht : 0 ≤ T := toll_nonneg (room w) _ _ _
  let p := min (1/2 : ℝ) (ε / (2*(T+1)))
  have hp : 0 < p := by unfold p; positivity
  have h₁ : p ≤ 1/2 := min_le_left _ _
  have h₂ : p * (2*(T+1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨C,hc,hdom⟩ := clipped hp h₁
  have hc₀ : 0 < C := by linarith
  filter_upwards [small (ε/(2*C)) (by positivity)] with i hi
  filter_upwards [hi] with N hN
  have v : price w.l w.r w.h w.K W p C (Y i N).g ≤ ε := by
    have t := (le_div_iff₀ (by positivity : 0 < 2*C)).mp hN
    change p*T + C*Bad Y i N ≤ ε
    linarith
  intro x hx y hy le a b
  exact ((Y i N).cert.compare _ _ hp hc hdom W x y hx.1 le hy.2 a b).trans
    (add_le_add le_rfl v)

theorem late_history (s : Chain Y d K) (small : Vanishes (Bad Y))
    (W : ℝ) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, Nonempty (History (Y i N) W ε n) := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => ⟨initial _ _ he⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := eventually_atTop.mp (ih.and (eventually_cheap small W he))
    refine eventually_atTop.mpr ⟨i+d, ?_⟩
    intro j hj
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' (show d ≤ j by omega)
    obtain ⟨a,b⟩ := hi u (by omega)
    filter_upwards [(tendsto_add_atTop_nat K).eventually (a.and b)] with N hN
    obtain ⟨⟨H⟩, cheap⟩ := hN
    exact extend_history H (s u N) cheap

def good (w : Window) (g : ℝ → ℝ) :=
  ∫ x in (w.l+w.c)..(w.r-w.c), clip (g x)

theorem good_bound {a : Sample w} {ε : ℝ} {n : ℕ}
    (b : Cheap a (threshold w n) ε) (t : History a (threshold w n) ε n) :
    good w a.g ≤ (1/2 : ℝ)^n * threshold w n + 2*ε := by
  obtain ⟨x,hx,gx⟩ := left_endpoint a.cert.budget n
  obtain ⟨y,hy,gy,q⟩ := right_endpoint t
  have hmid : w.l + w.c ≤ w.r-w.c := by linarith [w.width,w.space]
  have hxy := hx.2.trans (hmid.trans hy.1)
  have hxl : x ∈ Icc w.l w.r := ⟨hx.1, hxy.trans hy.2⟩
  have cmp := b x hxl y (horizon_sub w hy) hxy gx gy
  have u : IntervalIntegrable (fun z => clip (a.g z)) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hxy]
    exact clip_cont.comp_continuousOn (a.cert.cont.mono (Icc_subset_Icc hx.1 hy.2))
  refine (intervalIntegral.integral_mono_interval hx.2 hmid hy.1
    (Eventually.of_forall fun _ => clip_nonneg _) u).trans ?_
  linarith [a.cert.positive _ hxl]

theorem clipped_vanishes (s : Chain Y d K) (small : Vanishes (Bad Y)) :
    Vanishes (fun i N => good w (Y i N).g) := by
  intro ε he
  have hd : 0 < ε/3 := by positivity
  obtain ⟨n, hn⟩ := ((shrink w).eventually (gt_mem_nhds hd)).exists
  filter_upwards [late_history s small (threshold w n) hd n,
    eventually_cheap small (threshold w n) hd] with i h b
  filter_upwards [h,b] with N hN bN
  obtain ⟨j⟩ := hN
  exact (good_bound bN j).trans (by linarith)

end SlopeSelection

#print axioms SlopeSelection.eventually_cheap
#print axioms SlopeSelection.late_history
#print axioms SlopeSelection.good_bound
#print axioms SlopeSelection.clipped_vanishes
