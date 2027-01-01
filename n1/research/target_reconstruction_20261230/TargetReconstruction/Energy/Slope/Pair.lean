import TargetReconstruction.Energy.Slope.Endpoint
import TargetReconstruction.Energy.Slope.Inequality

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Pair.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The two normalized functions may use different good centres.
The physical interval, radius, growth constant, and volume must agree. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

def potential (V : ℝ) (f g : ℂ → ℂ) (x : ℝ) :=
  Real.log ‖f x‖ / V - Real.log ‖g x‖ / V

def slope (V : ℝ) (f g : ℂ → ℂ) (x : ℝ) :=
  (logDeriv f x).re / V - (logDeriv g x).re / V

structure Control (l r h K k M : ℝ) (u g G : ℝ → ℝ) : Prop where
  budget : Budget l r k M G
  upper : ∀ x ∈ Icc l r, u x ≤ G x
  positive : ∀ x ∈ Icc l r, 0 ≤ u x
  cont : ContinuousOn g (Icc l r)
  compare : ∀ p C, 0 < p → 1 ≤ C → Dominates p C → ∀ W a b, l ≤ a → a ≤ b → b ≤ r →
    G a ≤ W → G b ≤ W →
    (∫ x in a..b, clip (g x)) ≤ u b - u a + price l r h K W p C g

variable {l r h t V B k : ℝ} {f g : ℂ → ℂ} {E : Envelope l r h t V B f}
  {F : Envelope l r h t V B g}

theorem budget_add {M N : ℝ} {A D : ℝ → ℝ} (a : Budget l r k M A) (b : Budget l r k N D) :
    Budget l r k (M+N) (fun x => A x + D x) := by
  refine ⟨fun x hx => add_nonneg (a.pos _ hx) (b.pos _ hx), a.cont.add b.cont, ?_⟩
  intro c d hl hcd hr ξ s
  have ac : IntervalIntegrable (fun x => A (ξ x)) volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    exact a.cont.comp s.cont s.into
  have bc : IntervalIntegrable (fun x => D (ξ x)) volume c d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    exact b.cont.comp s.cont s.into
  rw [intervalIntegral.integral_add ac bc]
  exact add_le_add (a.bound _ _ hl hcd hr _ s) (b.bound _ _ hl hcd hr _ s)

def pair (d : Record E) (e : Record F) :
    Lifts l r h (2*heightCap h t B) (fun x => guard d x + guard e x) (slope V f g) where
  U := lift d
  V := lift e
  height := E.hh
  hol₁ := lift_holo d
  hol₂ := lift_holo e
  re₁ _ hz := lift_re d hz
  re₂ _ hz := lift_re e hz
  data x hx := by
    rw [flow, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg, Complex.sub_im,
      lift_im d hx, lift_im e hx]
    rfl
  top x hx := by linarith [lift_top d hx, lift_top e hx]
  guard x hx y hy := by
    rw [add_mul]
    exact add_le_add (lift_guard d hx hy) (lift_guard e hx hy)

theorem uniform_pair (A : Envelope l r h t V B f) (D : Envelope l r h t V B g)
    (a : ∀ x ∈ Icc l r, 0 < (f x).re) (b : ∀ x ∈ Icc l r, 0 < (g x).re)
    (ord : ∀ x ∈ Icc l r, ‖g x‖ ≤ ‖f x‖) (hk : 0 < k) :
    ∃ G, Control l r h (2*heightCap h t B) k (2*allowance l r t B k)
      (potential V f g) (slope V f g) G := by
  obtain ⟨d⟩ := produce A
  obtain ⟨e⟩ := produce D
  refine ⟨_, ⟨by rw [two_mul]; exact budget_add (budget d hk) (budget e hk), ?_, ?_,
    slope_cont (pair d e), ?_⟩⟩
  · intro x hx
    have t := guard_log e hx
    rw [neg_div] at t
    unfold potential
    linarith [guard_nonneg d x, div_nonpos_of_nonpos_of_nonneg (base_upper A hx) A.hv.le]
  · intro x hx
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (Real.log_le_log (norm_pos_iff.mpr (D.nz _ hx)) (ord _ hx)) D.hv.le)
  · intro p C hp hc hdom W u v hl huv hr hu hv
    exact interval_bound (pair d e) (fun x hx =>
      (log_base A hx (a _ hx)).sub (log_base D hx (b _ hx))) hp hc hdom hl huv hr hu hv

end SlopeSelection
