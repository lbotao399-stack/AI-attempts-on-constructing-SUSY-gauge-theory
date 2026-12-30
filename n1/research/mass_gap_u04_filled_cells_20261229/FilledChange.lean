import XuGap.FilledBasic

/-!
# Recovery of a fixed radius at a mixed output

The loss is a function of the degree and the gain is a function
of the cover. They are compared on each entry, before summing.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ : Type} {r R H : ℝ}

theorem shift (x : Entry Λ) (hR : 0 ≤ R)
    (hrR : R ≤ r * exp H) :
    price R 2 x ≤ exp (x.labels.card * H - 2 * x.cover) * price r 4 x := by
  refine (price_mono hR hrR le_rfl x).trans_eq ?_
  unfold price
  rw [mul_pow, ← exp_nat_mul]
  have he : exp (x.labels.card * H) * exp (2 * x.cover) =
      exp (x.labels.card * H - 2 * x.cover) * exp (4 * x.cover) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  calc
    _ = r ^ x.labels.card * (exp (x.labels.card * H) * exp (2 * x.cover)) * x.cost := by ring
    _ = _ := by rw [he]; ring

def gain (A T : ℝ) : ℝ := exp (-A) / (4 * (1 + T))

theorem gain_pos (A : ℝ) {T : ℝ} (hT : 0 ≤ T) : 0 < gain A T := by
  unfold gain
  positivity

theorem reserve {k n p m A T : ℝ} (hT : 0 ≤ T) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hm : 2 ≤ m) (hk : k ≤ p*m) (hn : A * (m - 1) ≤ n)
    (hA : 2*p*H + log (4*(1+T)) ≤ A) :
    exp (k*H - 2*n) ≤ gain A T := by
  have hd : 1 ≤ 4*(1+T) := by linarith
  have hlog := log_nonneg hd
  have ha : 0 ≤ A := le_trans (by positivity) hA
  have hk' : k ≤ 2 * p * (m - 1) := by
    linarith [mul_le_mul_of_nonneg_left hm hp]
  have hl : k*H - 2*n ≤ -A - log (4*(1+T)) := by
    have hx := mul_le_mul_of_nonneg_right hk' hH
    have hy := mul_le_mul_of_nonneg_right hA (show 0 ≤ m-1 by linarith)
    have hz := mul_le_mul_of_nonneg_left hm (add_nonneg ha hlog)
    linarith
  unfold gain
  rw [← exp_log (by linarith : (0:ℝ) < 4*(1+T)), ← exp_sub]
  exact exp_le_exp.mpr hl

theorem mixed_price (x : Entry Λ) {p m A T : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hrR : R ≤ r * exp H)
    (hT : 0 ≤ T) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hm : 2 ≤ m) (hk : (x.labels.card:ℝ) ≤ p*m) (hn : A * (m - 1) ≤ x.cover)
    (hA : 2*p*H + log (4*(1+T)) ≤ A) :
    price R 2 x ≤ gain A T * price r 4 x :=
  (shift x hR hrR).trans <| mul_le_mul_of_nonneg_right
    (reserve hT hp hH hm hk hn hA) (price_nonneg hr 4 x)

#print axioms XuGap.Filled.shift
#print axioms XuGap.Filled.gain
#print axioms XuGap.Filled.gain_pos
#print axioms XuGap.Filled.reserve
#print axioms XuGap.Filled.mixed_price

end XuGap.Filled
