import ChargeLimit.FastTail

/-! Constants for the mesh induction depend only on the number of
slots, the two orders and a bound on the total displacement. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

def factor (k j : ℕ) : ℕ → ℝ → ℝ
  | 0, R => (1+(R+2))^degree k + 1
  | m+1, R => 2 * factor k j m (R+2) + (1+R)^(degree k+j)

lemma factor_nonneg (k j m : ℕ) (hR : 0 ≤ R) : 0 ≤ factor k j m R := by
  induction m generalizing R with
  | zero => rw [factor]; positivity
  | succ m ih =>
    rw [factor]
    have := ih (R:=R+2) (by positivity)
    positivity

lemma rate_step {T H : ℝ} (k j m : ℕ) (hR : 0 ≤ R)
    (ha : 0 < a) (ha' : a ≤ 1) (hT : 0 ≤ T) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    factor k j m (R+2) * (a^m+T) * K * H * (2*a) +
      T * ((1+R)^(degree k+j)*K) * H ≤ factor k j (m+1) R * (a^(m+1)+T) * K * H := by
  simp only [factor]
  have hc := factor_nonneg k j m (R:=R+2) (by positivity)
  have he : a * (a^m+T) ≤ a^(m+1)+T := by
    rw [mul_add,pow_succ',add_le_add_iff_left]
    exact mul_le_of_le_one_left hT ha'
  have ht : T ≤ a^(m+1)+T := le_add_of_nonneg_left (by positivity)
  calc
    _ = (2 * factor k j m (R+2) * (a * (a^m+T)) +
        (1+R)^(degree k+j) * T) * K * H := by ring
    _ ≤ (2 * factor k j m (R+2) * (a^(m+1)+T) +
        (1+R)^(degree k+j) * (a^(m+1)+T)) * K * H := by gcongr
    _ = _ := by ring

end ChargeLimit.Cubes
