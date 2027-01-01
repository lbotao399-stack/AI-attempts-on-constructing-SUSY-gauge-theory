import ChargeLimit.MatchData

/-! Balancing the error of the saddle approximation against the cubic probe error. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle.Matching

open Gibbs (m m_pos)
open Fluctuation (shift signedShift rateShift signedRateShift gaugeForm signedForm pf)
open Laplace.Probe (extent m_one length_le)
open Chart.Coordinates (total_small total_nonneg)
open ComplexLink (length_norm length_scale length_sq length_nonneg)
variable {N : ℕ+} {β r R δ a s t u C K B : ℝ} {c : SU2 → ℝ} {A : Tree.Links N}


def size (N : ℕ+) (β : ℝ) := (m N:ℝ)^6 * errorScale N β

def balance (N : ℕ+) (β : ℝ) := size N β ^ (1/3:ℝ)

lemma size_pos (N : ℕ+) (hb : 1 ≤ β) : 0 < size N β :=
  mul_pos (pow_pos (m_pos _) _) (scale_pos _ hb)

lemma balance_pos (N : ℕ+) (hb : 1 ≤ β) : 0 < balance N β :=
  Real.rpow_pos_of_pos (size_pos _ hb) _

lemma cube (N : ℕ+) (hb : 1 ≤ β) :
    balance N β ^ 3 = size N β := by
  rw [balance,← Real.rpow_mul_natCast (size_pos N hb).le]
  norm_num

lemma width_small (hb : 1 ≤ β) (hu : balance N β ≤ 1) :
    width N β ≤ balance N β :=
  (width_le _ hb).trans ((le_mul_of_one_le_left (scale_pos N hb).le
    (one_le_pow₀ (m_one N) (n:=6))).trans ((cube N hb).ge.trans
    (pow_le_of_le_one (balance_pos N hb).le hu (by decide))))

lemma fitted (hb : 1 ≤ β) (hu : balance N β < r) :
    Scale (m N) (errorScale N β) r (balance N β) :=
  ⟨balance_pos _ hb,hu,(cube _ hb).ge⟩

end ChargeLimit.Saddle.Matching
