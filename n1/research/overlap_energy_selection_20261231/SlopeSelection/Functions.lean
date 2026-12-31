import SlopeSelection.Shift

/-! Construct the data used by the endpoint argument at every finite
lattice. The potential is a ratio of two functions on a single history. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

variable {X : Model}

theorem depth_control (h : Facts X) {k : ℝ} (hk : 0 < k) :
    ∃ M K : ℝ, 0 ≤ M ∧ ∀ i N, ∃ G, Control X.lo X.hi (rise X.R) K k M
      (depth X i N) (speed X i N) G := by
  obtain ⟨A,B,ha,hb,s⟩ := supplies h
  refine ⟨2 * allowance X.lo X.hi (X.R/2) (A+B) k,
    2 * heightCap (rise X.R) (X.R/2) (A+B), ?_, fun i N => ?_⟩
  · have ht := h.R
    have a := constant_nonneg (show 0 < X.R/2 by linarith) (add_nonneg ha hb)
    have b := ray_nonneg hk (sub_nonneg.mpr (ordered h).le)
    have c := density_nonneg (add_nonneg ha hb)
    have d := sub_nonneg.mpr (ordered h).le
    unfold allowance polePrice
    positivity
  · have p := offset_pos X i N
    have q := offset_le X i N
    obtain ⟨u⟩ := s i N _ (add_pos p one_pos) (by linarith)
    obtain ⟨v⟩ := s i N _ p (by linarith)
    have b (a) (ha : (0 : ℝ) < a) (x) (hx : x ∈ Icc X.lo X.hi) :
        0 < (normalize A (X.V i) (blend X i N a) x).re := by
      rw [re_normalize]
      exact mul_pos (Real.exp_pos _) (blend_pos h _ _ ha hx)
    obtain ⟨G,hG⟩ := uniform_pair u v (b _ (add_pos p one_pos)) (b _ p) (by
      intro x hx
      rw [norm_normalize, norm_normalize, norm_blend h _ _ p hx, norm_blend h _ _ (add_pos p one_pos) hx]
      exact mul_le_mul_of_nonneg_left (by linarith [(h.real i N x hx).2.1]) (Real.exp_pos _).le) hk
    exact ⟨G, unscale (fun _ hx => blend_pos h i N (add_pos p one_pos) hx)
      (fun _ hx => blend_pos h i N p hx) G hG⟩

theorem depth_step (h : Facts X) (i N : ℕ) {x y : ℝ} (hx : x ∈ Icc X.lo X.hi)
    (hy : y ∈ Icc X.lo X.hi) (eq : (X.b (i+X.k) N x).re = (X.b i (N+X.K) y).re) :
    depth X (i+X.k) N x * X.V (i+X.k) = depth X i (N+X.K) y * X.V i := by
  have same : X.rat (i+X.k) N x = X.rat i (N+X.K) y := by
    rw [Model.rat, Model.rat, eq, h.same]
  rw [depth_formula h _ _ hx, depth_formula h _ _ hy, same, offset_move,
    div_mul_cancel₀ _ (vpos h _).ne', div_mul_cancel₀ _ (vpos h _).ne']

def positiveLoss (X : Model) (i N : ℕ) :=
  ∫ x in (X.lo+X.C₁)..(X.hi-X.C₁), clip (speed X i N x)

def negativeLoss (X : Model) (i N : ℕ) := loss X.lo X.hi (speed X i N)

theorem step_bound (h : Facts X) (i N : ℕ) {x y : ℝ} (hx : x ∈ Icc X.lo X.hi)
    (hy : y ∈ Icc X.lo X.hi) (eq : (X.b (i+X.k) N x).re = (X.b i (N+X.K) y).re)
    (p : 0 ≤ depth X (i+X.k) N x) :
    2 * depth X (i+X.k) N x ≤ depth X i (N+X.K) y := by
  apply le_of_mul_le_mul_right _ (vpos h i)
  rw [← depth_step h i N hx hy eq, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.volume_step i) p

theorem transfer (h : Facts X) (small : Vanishes (negativeLoss X)) :
    Vanishes (positiveLoss X) := by
  obtain ⟨k,hk,hk',step⟩ := beta_shift h
  obtain ⟨M,K,hm,cert⟩ := depth_control h hk
  let w : Window := ⟨X.lo,X.hi,X.C₁,k,M,rise X.R,K,hm,hk',h.C₁,h.space⟩
  choose G hG using cert
  let Y (i N : ℕ) : Sample w := ⟨depth X i N, speed X i N, G i N, hG i N⟩
  have a : Chain Y X.k X.K := by
    intro i N
    obtain ⟨ξ,s,e⟩ := step i N
    refine ⟨ξ,s, fun x hx => ⟨(e x hx).1, ?_⟩⟩
    have hx' := right_sub h hx
    exact step_bound h i N hx' (s.into hx) (e x hx).2 ((hG _ _).positive x hx')
  have b : Vanishes (Bad Y) := by
    simpa only [Bad, Y, w] using show Vanishes (fun i N => loss X.lo X.hi (speed X i N)) from small
  have c := clipped_vanishes a b
  unfold positiveLoss
  simpa only [good, Y, w] using c

theorem speed_cont (h : Facts X) (i N : ℕ) :
    ContinuousOn (speed X i N) (Icc X.lo X.hi) := by
  obtain ⟨_,_,_,k⟩ := depth_control h zero_lt_one
  obtain ⟨_,b⟩ := k i N
  exact b.cont

end SlopeSelection

#print axioms SlopeSelection.depth_control
#print axioms SlopeSelection.depth_step
#print axioms SlopeSelection.step_bound
#print axioms SlopeSelection.transfer
#print axioms SlopeSelection.speed_cont
