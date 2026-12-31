import PressureRatio.Envelopes

/-! Use the same allowance for every diagonal sample, following RealSlopes.real_depth_control. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem controls (g : Input X u) {k : ℝ} (hk : 0 < k) :
    ∃ M K : ℝ, 0 ≤ M ∧ ∀ i N, ∃ G, Control X.lo X.hi (rise X.R) K k M
      (depth (panel X u) i N) (speed (panel X u) i N) G := by
  obtain ⟨A,B,ha,hb,s⟩ := supplies g
  refine ⟨2 * allowance X.lo X.hi (X.R/2) (A+B) k,
    2 * heightCap (rise X.R) (X.R/2) (A+B), ?_, fun i N => ?_⟩
  · have ht := g.raw.R
    have ord : X.lo < X.hi := real_ordered (X := row X (u 0)) (at_row g 0)
    have a := constant_nonneg (show 0 < X.R/2 by linarith) (add_nonneg ha hb)
    have b := ray_nonneg hk (sub_nonneg.mpr ord.le)
    have c := density_nonneg (add_nonneg ha hb)
    have d := sub_nonneg.mpr ord.le
    unfold allowance polePrice
    positivity
  · have h := at_row g i
    have p := offset_pos (row X (u i)) i N
    have q := offset_le (row X (u i)) i N
    obtain ⟨up⟩ := s i N _ (add_pos p one_pos) (by linarith)
    obtain ⟨v⟩ := s i N _ p (by linarith)
    have b (a) (ha : (0 : ℝ) < a) (x) (hx : x ∈ Icc X.lo X.hi) :
        0 < (normalize A (X.V i) (blend (row X (u i)) i N a) x).re := by
      rw [re_normalize]
      exact mul_pos (Real.exp_pos _) (real_blend_pos h _ _ ha hx)
    obtain ⟨G,hG⟩ := uniform_pair up v (b _ (add_pos p one_pos)) (b _ p) (by
      intro x hx
      rw [norm_normalize, norm_normalize, real_norm_blend h _ _ p hx, real_norm_blend h _ _ (add_pos p one_pos) hx]
      exact mul_le_mul_of_nonneg_left (by linarith [(h.real i N x hx).2.1]) (Real.exp_pos _).le) hk
    exact ⟨G, unscale (fun _ hx => real_blend_pos h i N (add_pos p one_pos) hx)
      (fun _ hx => real_blend_pos h i N p hx) G hG⟩

end PressureRatio

#print axioms PressureRatio.controls
