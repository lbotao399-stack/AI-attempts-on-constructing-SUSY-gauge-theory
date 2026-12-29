import SeaPhysical
import SeaIncidence

/-! A single summable estimate for all four choices of a physical pair.
The two readings use the same choices at every height. -/

noncomputable section
open scoped Matrix
open Finset Overlap.SeaMass XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualD01SpectralProjection
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1300000

variable {n : ℕ} [NeZero n] (β m : ℝ) (U : Config n)

theorem read_sub (c : ℝ) (k : Bool × Bool) (v w u : Slot n → ℂ) :
    readBin U m c k (v-w) u = readBin U m c k v u - readBin U m c k w u := by
  rcases k with ⟨a,b⟩
  cases a <;> cases b <;> simp [readBin,binPair,rawPair,unitBin,Matrix.sub_vecMul,sub_dotProduct]
  ring

variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) (hm' : m ≤ 1)
include ha hm hm'

theorem read_price (k : ℝ → Bool × Bool) (v u : Slot n → ℂ) :
    (∑ c ∈ heights U, ‖readBin U m c (k c) v u‖) ≤
    rowSize (v ᵥ* (massive U m)⁻¹) * rowSize u := by
  refine (sum_le_sum (fun c hc => read_cap β m U ha hm hm' c
    (heights_nonneg U hc) (k c) v u)).trans ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [size_parseval,size_parseval,Real.sqrt_sq (size_nonneg _),Real.sqrt_sq (size_nonneg _)]

theorem read_change (k : ℝ → Bool × Bool) (v u v' u' : Slot n → ℂ) :
    (∑ c ∈ heights U, ‖readBin U m c (k c) v u - readBin U m c (k c) v' u'‖) ≤
      rowSize ((v-v') ᵥ* (massive U m)⁻¹) * rowSize u +
      rowSize ((u-u') ᵥ* (massive U m)⁻¹) * rowSize v' := by
  refine le_trans ?_ (add_le_add (read_price β m U ha hm hm' k (v-v') u)
    (read_price β m U ha hm hm' k (u-u') v'))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  rw [read_sub,read_sub,read_skew β m U ha hm c (k c) u v',
    read_skew β m U ha hm c (k c) u' v',neg_sub_neg,norm_sub_rev (readBin U m c (k c) v' u')]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

omit ha hm hm'

variable {Ω : Type*} (s : ActualU1ResidualStage) (links : Ω → s.reference.gaugeConfig)
  (d : ℕ) (z z' : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)

def flagged (p : Plan d) (ω : Ω) (i : Fin d) (c : ℝ) : ℂ :=
  entries d p id (fun v u =>
    readBin (links ω) s.mass c (k p ω c v u) (z ω v) (z ω u)) i

theorem both_parts (p : Plan d) (ω : Ω) (i : Fin d) (c : ℝ) :
    flagged s links d z (fun _ _ _ _ _ => (true,true)) p ω i c =
      signedBin s links d z p ω i c := rfl

theorem flagged_cap (hr : 0 < s.rho) (p : Plan d)
    (ω : Ω) (had : gaugeDensity s.reference.beta (links ω) ≠ 0)
    {R : ℝ} (hz : ∀ j, rowSize (z ω j) ≤ R) (i : Fin d) :
    (∑ c ∈ heights (links ω), ‖flagged s links d z k p ω i c‖) ≤ R^2 / s.mass := by
  have h := residual_mass_pos s hr
  obtain ⟨v,u,hvu⟩ := positions d p id i
  have b := (read_price _ _ _ had h s.mass_le_one (fun c => k p ω c v u) (z ω v) (z ω u)).trans
    (mul_le_mul_of_nonneg_right (inverse_cap _ _ _ had h s.mass_le_one _) (size_nonneg _))
  rw [div_mul_eq_mul_div] at b
  have b' := b.trans (div_le_div_of_nonneg_right (mul_le_mul (hz v) (hz u)
    (size_nonneg _) ((size_nonneg _).trans (hz v))) h.le)
  rw [← sq] at b'
  rcases hvu with hvu|hvu <;> simpa only [flagged,hvu,norm_neg] using b'

theorem flagged_prices (hr : 0 < s.rho)
    (ω : Ω) (had : gaugeDensity s.reference.beta (links ω) ≠ 0)
    {R : ℝ} (hz : ∀ j, rowSize (z ω j) ≤ R ∧ rowSize (z' ω j) ≤ R)
    (p : Plan d) :
    (∑ i, price (heights (links ω)) (flagged s links d z k p ω)
             (flagged s links d z' k p ω) i) ≤
        R * ∑ j, rowDifference s links d z z' j ω := by
  rw [mul_sum]
  apply incidence (fun j => R * rowDifference s links d z z' j ω) (heights (links ω))
    (fun c v u => readBin (links ω) s.mass c (k p ω c v u) (z ω v) (z ω u))
    (fun c v u => readBin (links ω) s.mass c (k p ω c v u) (z' ω v) (z' ω u)) _ d p id
  intro v u
  have a := read_change _ _ _ had (residual_mass_pos s hr) s.mass_le_one
    (fun c => k p ω c v u) (z ω v) (z ω u) (z' ω v) (z' ω u)
  dsimp only
  rw [mul_comm R,mul_comm R]
  exact a.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hz u).1 (size_nonneg _))
    (mul_le_mul_of_nonneg_left (hz v).2 (size_nonneg _)))

#print axioms XuGap.PositiveHistory.read_sub
#print axioms XuGap.PositiveHistory.read_price
#print axioms XuGap.PositiveHistory.read_change
#print axioms XuGap.PositiveHistory.both_parts
#print axioms XuGap.PositiveHistory.flagged_cap
#print axioms XuGap.PositiveHistory.flagged_prices

end XuGap.PositiveHistory
