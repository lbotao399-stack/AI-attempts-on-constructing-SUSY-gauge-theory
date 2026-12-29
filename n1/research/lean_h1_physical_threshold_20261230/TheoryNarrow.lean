import TheoryBand
import TheoryTail

/-!
# Every normalized minimizing sequence concentrates immediately above the edge
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

def Minimizes (e : ℝ) (v : ℕ → T.U.smooth) : Prop :=
  (∀ n, ⟪(T.Ω : T.H), (v n : T.H)⟫_ℂ = 0) ∧ (∀ n, ‖(v n : T.H)‖ = 1) ∧
    Tendsto (fun n => (⟪(v n : T.H), (T.U.P 0 (v n) : T.H)⟫_ℂ).re) atTop (𝓝 e)

theorem tail_zero (h : SYM T) (M : Model T) {v : ℕ → T.U.smooth}
    (hv : Minimizes (T := T) (edge M) v) {d : ℝ} (hd : edge M < d) :
    Tendsto (fun n => ‖(v n : T.H) - M.J.cut d (v n)‖) atTop (𝓝 0) := by
  have lim := (hv.2.2.sub_const (edge M)).div_const (d - edge M)
  rw [sub_self, zero_div] at lim
  have bnd (n : ℕ) : ‖(v n : T.H) - M.J.cut d (v n)‖^2 ≤
      ((⟪(v n : T.H), (T.U.P 0 (v n) : T.H)⟫_ℂ).re - edge M) / (d - edge M) := by
    rw [le_div_iff₀ (sub_pos.mpr hd), mul_comm]
    simpa only [hv.2.1 n, one_pow, mul_one] using tail_estimate h M hd.le (v n) (hv.1 n)
  have sq := squeeze_zero (fun n => sq_nonneg _) bnd lim
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using sq.sqrt

theorem near_cut (b : Base T) (x : T.H) (e : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∃ d : ℝ, e < d ∧ ‖b.J.cut d x - b.J.cut e x‖ < ε := by
  let a (n : ℕ) := e + 1/((n : ℝ) + 1)
  have above (n) : e < a n := lt_add_of_pos_right _ (by positivity)
  have lim : Tendsto a atTop (𝓝 e) := by
    simpa [a] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add e
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp
    (cut_from_above b x (fun i => (above i).le) lim) ε pos).exists
  exact ⟨a n, above n, by simpa only [dist_eq_norm] using hn⟩

#print axioms GoT.Physical.Minimizes
#print axioms GoT.Physical.tail_zero
#print axioms GoT.Physical.near_cut
end GoT.Physical
