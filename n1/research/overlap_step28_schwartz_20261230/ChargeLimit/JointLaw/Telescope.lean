import ChargeLimit.JointLaw.Sweep

/-! One logarithmic increment is controlled by a conditional test of exactly prescribed Haar mass. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

def ratio (τ : ℝ) (p : Face) (W : Fan → ℝ) (X : Fan) := τ * W X / average p W X

def logRead (W : Fan → ℝ) (y : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :=
  Real.log (observe W y U)

lemma log_cont (hw : Continuous W) (hp : ∀ X, 0 < W X) (y : Paper.Lattice (N*2)) :
    Continuous (logRead W y) :=
  (observe_cont hw y).log fun _ => (hp _).ne'

lemma ratio_cont (τ : ℝ) (p : Face) (hw : Continuous W) (hp : ∀ X, 0 < W X) :
    Continuous (ratio τ p W) :=
  (continuous_const.mul hw).div (average_cont p hw) fun X => (average_pos p hw hp X).ne'

lemma ratio_pos (ht : 0 < τ) (p : Face) (hw : Continuous W) (hp : ∀ X, 0 < W X) (X : Fan) :
    0 < ratio τ p W X := div_pos (mul_pos ht (hp X)) (average_pos p hw hp X)

lemma ratio_mass (τ : ℝ) (p : Face) (hw : Continuous W) (hp : ∀ X, 0 < W X) (X : Fan) :
    average p (ratio τ p W) X = τ := by
  have he := average_pos p hw hp X
  rw [average]
  simp only [ratio,average_update]
  rw [integral_div,integral_const_mul,← average,mul_div_cancel_right₀ _ he.ne']

lemma log_ratio_le (ht : 0 < τ) (p : Face) (hw : Continuous W) (hp : ∀ X, 0 < W X)
    (X : Fan) :
    Real.log (W X) - Real.log (average p W X) - (-Real.log τ) ≤
      Real.log (1 + ratio τ p W X) := by
  have he := Real.log_le_log (ratio_pos ht p hw hp X) (le_add_of_nonneg_left zero_le_one)
  conv_lhs at he =>
    rw [ratio,Real.log_div (mul_pos ht (hp X)).ne' (average_pos p hw hp X).ne',
      Real.log_mul ht.ne' (hp X).ne']
  linarith only [he]

end ChargeLimit.JointLaw
