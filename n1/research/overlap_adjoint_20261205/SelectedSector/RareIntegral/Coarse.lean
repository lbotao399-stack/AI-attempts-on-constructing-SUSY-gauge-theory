import RareIntegral.Mass

/-! Uniform nearby jet bounds for a single selected branch. Only the differentiated factors carry support lengths and positive-order rates. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open Filter Topology MeasureTheory
open WickJets (priced)
open ProtectedIntegral (Form amplitude)
open scoped ContDiff
open Classical
variable {k N : ℕ} {R D A B L : ℝ} {z w : ℂ} {v : Fin k → Fin 3 → ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
    {Z : E → Fin k → Fin 3 → ℝ} {W : E → ℂ}
    (hr : 0 < R) (ha : 0 ≤ A) (hd : 0 ≤ D) (hl : 0 ≤ L) (hb : 0 ≤ B)
    (p : ∀ j, HeldChart.speed N u A D (fun r => Z r j)) (q : priced N u L 1 W)

def speed (m : Form) (N k : ℕ) (R A D L B : ℝ) :=
  ProtectedIntegral.speed m N (L+k*rate N R A D) B + (2+k)*rate N R A D

include hr ha hd hl hb in
theorem speed_nn (m : Form) (N k : ℕ) : 0 ≤ speed m N k R A D L B := by
  have r := rate_nn hr ha hd N
  exact add_nonneg (ProtectedIntegral.speed_nn _ _ (by positivity) hb) (by positivity)

theorem zero_bound (hd : 0 ≤ D) (hb : 0 ≤ B) : priced N u D B (fun _ => (0:ℂ)) :=
  (WickJets.priced.const N u hd (0:ℂ)).enlarge hd le_rfl (norm_nonneg _) (by simpa using hb)

include hr ha hd hl hb p q in
theorem coarse (m : Form) (ok : Prop) (b : Choice k) (cap : m = .exponent → ‖z‖ ≤ B) :
    priced N u (speed m N k R A D L B) (2*amplitude m z)
      (fun w => branch m ok R z (W w) (Z w) b) := by
  have r := rate_nn hr ha hd N
  have rl : 0 ≤ L+k*rate N R A D := by positivity
  have rs := ProtectedIntegral.speed_nn m N rl hb
  have ex : 0 ≤ (2+(k:ℝ))*rate N R A D := by positivity
  have cost := speed_nn hr ha hd hl hb m N k
  have price := ProtectedIntegral.amplitude_nn m z
  have z₀ : priced N u (speed m N k R A D L B) (2*amplitude m z)
      (fun _ => (0:ℂ)) := zero_bound cost (by positivity)
  have a := ProtectedIntegral.factor m z rl cap
    (q.enlarge hl (le_add_of_nonneg_right (by positivity)) zero_le_one le_rfl)
  have pay : amplitude m z ≤ 2*amplitude m z := by linarith
  by_cases h : ok ∧ m = .exponent
  · rcases h with ⟨good,rfl⟩
    have e := q.mul (interior_cost hr ha hd p)
    rw [one_mul] at e
    have j := ProtectedIntegral.factor .exponent z rl cap e
    rcases b with _|(_|i) <;> simp [branch,good]
    · exact z₀
    · exact j.enlarge rs (le_add_of_nonneg_right ex) price pay
    have d := (a.sub j).mul (exit_cost hr ha hd p i)
    rw [mul_one,← two_mul] at d
    exact d
  cases b <;> simp only [branch,if_neg h]
  · exact a.enlarge rs (le_add_of_nonneg_right ex) price pay
  exact z₀

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.speed
#print axioms XuGap.RareIntegral.speed_nn
#print axioms XuGap.RareIntegral.zero_bound
#print axioms XuGap.RareIntegral.coarse
