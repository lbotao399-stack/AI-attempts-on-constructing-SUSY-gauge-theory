import ChargeLimit.Periodic.Ratio

/-! A common scale for a family of rectangular matrices. All bounds are in Hilbert operator norm. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq J] [DecidableEq L] {n K M R : ℝ} {t : ℂ}
  {A B : ℂ → Mat I J} {C : ℂ → Mat J L} {D : ℂ → Mat I I}

structure Bound (n K : ℝ) (A : ℂ → Mat I J) : Prop where
  one : 1 ≤ K
  estimate : ∀ t : ℂ, K * (n * ‖t‖) < 1 →
    ‖A t‖ ≤ K ∧ ‖A t - A 0‖ ≤ K * (n * ‖t‖)

lemma Bound.pos (ha : Bound n K A) : 0 < K := zero_lt_one.trans_le ha.one

lemma Bound.at_zero (ha : Bound n K A) : ‖A 0‖ ≤ K :=
  (ha.estimate _ (by simp)).1

lemma Bound.mono (ha : Bound n K A) (hn : 0 ≤ n) (hk : K ≤ M) : Bound n M A := by
  refine ⟨ha.one.trans hk,fun z hz => ?_⟩
  have h := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ n*‖z‖)
  obtain ⟨he,hf⟩ := ha.estimate z (h.trans_lt hz)
  exact ⟨he.trans hk,hf.trans h⟩

lemma Bound.const {V : Mat I J} (hk : 1 ≤ K) (hn : 0 ≤ n) (hv : ‖V‖ ≤ K) :
    Bound n K (fun _ => V) := by
  have hp := zero_lt_one.trans_le hk
  exact ⟨hk,fun z _ => ⟨hv,by rw [sub_self,norm_zero]; positivity⟩⟩

lemma Bound.unit (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (hn : 0 ≤ n) :
    Bound n 1 (fun _ => (1 : Mat I I)) := Bound.const le_rfl hn (le_of_eq norm_one)

lemma Bound.make (hn : 0 ≤ n) (hk : 1 ≤ K) (hb : ‖A 0‖ ≤ K)
    (hd : ∀ t : ℂ, n * ‖t‖ < 1 → ‖A t - A 0‖ ≤ K * (n * ‖t‖)) :
    Bound n (K+1) A := by
  have hp := zero_lt_one.trans_le hk
  refine ⟨by linarith,fun z hz => ?_⟩
  have hx : 0 ≤ n * ‖z‖ := by positivity
  have ht := hd z (by nlinarith)
  refine ⟨?_,ht.trans (mul_le_mul_of_nonneg_right (by linarith) hx)⟩
  exact (norm_le_norm_sub_add (A z) (A 0)).trans (by nlinarith)

end ChargeLimit.VectorLoop.WindowBound
