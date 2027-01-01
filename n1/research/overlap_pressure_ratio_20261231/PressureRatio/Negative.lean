import PressureRatio.Expense
import PressureRatio.Secants
import PressureRatio.Undo

/-! The diagonal moment and sign estimates apply before choosing any cutoff subsequence. Apply the stopping argument of RealSlopes.Sign on the frozen row. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

theorem small_limits (g : Input X u) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {c D P}, StrictMono c → PairLimit (row X (u i)) c D P →
      (∫ x in Icc X.lo X.hi, clip (-velocity (row X (u i)) D P 1 i x)) < ε := by
  obtain ⟨θ,t,C,hC,m⟩ := moment g
  obtain ⟨a,r,b,vb,A⟩ := common_rates g
  let B := 4 * Real.pi ^ 2 / 3
  have bp : 0 < B := by unfold B; positivity
  let M := volume.real (Icc X.lo X.hi) + C.toReal
  have mp : 0 < M + 1 := by unfold M; positivity
  let δ := ε / (M + 1)
  have dp : 0 < δ := div_pos p mp
  have e : δ * M < ε := by
    rw [show ε = δ * (M + 1) from (div_mul_cancel₀ ε mp.ne').symm]
    exact mul_lt_mul_of_pos_left (lt_add_one _) dp
  filter_upwards [row_sign g (-Real.log δ / θ) (δ/B/b) (div_pos (div_pos dp bp) vb)] with i hi
  intro c D P hc s
  have f0 := at_row g i
  obtain ⟨b₀,b₁⟩ := expense g hC m i s
  apply lt_of_le_of_lt _ e
  refine priced dp (real_lower_clip f0 s hc i).1 b₀ b₁ ?_
  filter_upwards [ae_all_iff.2 (seen_ae (X := row X (u i)) f0 s hc)] with x hx
  have int := (hx i).1
  obtain ⟨z,v,hz,w⟩ := actual_limits r (A i) int (c := c)
    (H := fun j => deficit (row X (u i)) D j x) (r := fun j => share D P j x)
    (p := fun j => reading (row X (u i)) D P 1 j x) fun j => (hx j).2
  obtain ⟨f,k⟩ := unit_bounds i (hx i).2.pos (hx i).2.upper
  refine stop_loss t dp bp (le_trans (by positivity) f) k ?_
  intro affordable
  have small := hi x int _ (hc.comp hz) _ _ _ (w i).2.1 affordable
  rw [← neg_div, div_le_iff₀ (r.trans_le (w i).1.1)] at small
  exact small.trans ((mul_le_mul_of_nonneg_left (w i).1.2
    (div_pos (div_pos dp bp) vb).le).trans (div_mul_cancel₀ _ vb.ne').le)

theorem negative (g : Input X u) : Vanishes (negativeLoss (panel X u)) := by
  intro ε p
  filter_upwards [small_limits g p] with i k
  by_contra hn
  obtain ⟨t,ht,et⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨z,hz,D,P,s⟩ := real_extract (at_row g i) t
  have m := (real_lower_clip (at_row g i) s (ht.comp hz) i).2
  obtain ⟨j,hj⟩ := (m.eventually (gt_mem_nhds (k (ht.comp hz) s))).exists
  exact et (z j) (le_of_lt hj)

end PressureRatio

#print axioms PressureRatio.small_limits
#print axioms PressureRatio.negative
