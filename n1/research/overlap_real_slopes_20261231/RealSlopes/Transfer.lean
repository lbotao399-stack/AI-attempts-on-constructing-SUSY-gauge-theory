import RealSlopes.Uniform
import RealSlopes.Shift
import SlopeSelection.Functions

/-! Apply the unchanged clipped integral theorem and the original shift chain to the normalized partitions. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

theorem real_depth_control (h : RealData X) {k : ℝ} (hk : 0 < k) :
    ∃ M K : ℝ, 0 ≤ M ∧ ∀ i N, ∃ G, Control X.lo X.hi (rise X.R) K k M
      (depth X i N) (speed X i N) G := by
  obtain ⟨A,B,ha,hb,s⟩ := real_supplies h
  refine ⟨2 * allowance X.lo X.hi (X.R/2) (A+B) k,
    2 * heightCap (rise X.R) (X.R/2) (A+B), ?_, fun i N => ?_⟩
  · have ht := h.R
    have a := constant_nonneg (show 0 < X.R/2 by linarith) (add_nonneg ha hb)
    have b := ray_nonneg hk (sub_nonneg.mpr (real_ordered h).le)
    have c := density_nonneg (add_nonneg ha hb)
    have d := sub_nonneg.mpr (real_ordered h).le
    unfold allowance polePrice
    positivity
  · have p := offset_pos X i N
    have q := offset_le X i N
    obtain ⟨u⟩ := s i N _ (add_pos p one_pos) (by linarith)
    obtain ⟨v⟩ := s i N _ p (by linarith)
    have b (a) (ha : (0 : ℝ) < a) (x) (hx : x ∈ Icc X.lo X.hi) :
        0 < (normalize A (X.V i) (blend X i N a) x).re := by
      rw [re_normalize]
      exact mul_pos (Real.exp_pos _) (real_blend_pos h _ _ ha hx)
    obtain ⟨G,hG⟩ := uniform_pair u v (b _ (add_pos p one_pos)) (b _ p) (by
      intro x hx
      rw [norm_normalize, norm_normalize, real_norm_blend h _ _ p hx, real_norm_blend h _ _ (add_pos p one_pos) hx]
      exact mul_le_mul_of_nonneg_left (by linarith [(h.real i N x hx).2.1]) (Real.exp_pos _).le) hk
    exact ⟨G, unscale (fun _ hx => real_blend_pos h i N (add_pos p one_pos) hx)
      (fun _ hx => real_blend_pos h i N p hx) G hG⟩

theorem real_depth_step (h : RealData X) (i N : ℕ) {x y : ℝ} (hx : x ∈ Icc X.lo X.hi)
    (hy : y ∈ Icc X.lo X.hi) (eq : (X.b (i+X.k) N x).re = (X.b i (N+X.K) y).re) :
    depth X (i+X.k) N x * X.V (i+X.k) = depth X i (N+X.K) y * X.V i := by
  have same : X.rat (i+X.k) N x = X.rat i (N+X.K) y := by
    rw [Model.rat, Model.rat, eq, h.same]
  rw [real_depth_formula h _ _ hx, real_depth_formula h _ _ hy, same, offset_move,
    div_mul_cancel₀ _ (real_vpos h _).ne', div_mul_cancel₀ _ (real_vpos h _).ne']

theorem real_step_bound (h : RealData X) (i N : ℕ) {x y : ℝ} (hx : x ∈ Icc X.lo X.hi)
    (hy : y ∈ Icc X.lo X.hi) (eq : (X.b (i+X.k) N x).re = (X.b i (N+X.K) y).re)
    (p : 0 ≤ depth X (i+X.k) N x) :
    2 * depth X (i+X.k) N x ≤ depth X i (N+X.K) y := by
  apply le_of_mul_le_mul_right _ (real_vpos h i)
  rw [← real_depth_step h i N hx hy eq, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.volume_step i) p

theorem real_transfer (h : RealData X) (small : Vanishes (negativeLoss X)) :
    Vanishes (positiveLoss X) := by
  obtain ⟨k,hk,hk',step⟩ := real_beta_shift h
  obtain ⟨M,K,hm,cert⟩ := real_depth_control h hk
  let w : Window := ⟨X.lo,X.hi,X.C₁,k,M,rise X.R,K,hm,hk',h.C₁,h.space⟩
  choose G hG using cert
  let Y (i N : ℕ) : Sample w := ⟨depth X i N, speed X i N, G i N, hG i N⟩
  have a : Chain Y X.k X.K := by
    intro i N
    obtain ⟨ξ,s,e⟩ := step i N
    refine ⟨ξ,s, fun x hx => ⟨(e x hx).1, ?_⟩⟩
    have hx' := real_right_sub h hx
    exact real_step_bound h i N hx' (s.into hx) (e x hx).2 ((hG _ _).positive x hx')
  have b : Vanishes (Bad Y) := by
    simpa only [Bad, Y, w] using show Vanishes (fun i N => loss X.lo X.hi (speed X i N)) from small
  have c := clipped_vanishes a b
  unfold positiveLoss
  simpa only [good, Y, w] using c

theorem real_speed_cont (h : RealData X) (i N : ℕ) :
    ContinuousOn (speed X i N) (Icc X.lo X.hi) := by
  obtain ⟨_,_,_,k⟩ := real_depth_control h zero_lt_one
  obtain ⟨_,b⟩ := k i N
  exact b.cont

end RealSlopes

#print axioms RealSlopes.real_depth_control
#print axioms RealSlopes.real_depth_step
#print axioms RealSlopes.real_step_bound
#print axioms RealSlopes.real_transfer
#print axioms RealSlopes.real_speed_cont
