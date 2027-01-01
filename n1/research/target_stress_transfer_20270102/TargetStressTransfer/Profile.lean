import TargetStressTransfer.Dilation
import TargetStressTransfer.Scale

/-! A fixed vector of complex tests contracts the full family. Scale the real test, without selecting a Hermitian part. -/

namespace TargetStressTransfer
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band TargetStressDecay
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
local notation "Op" => H →L[ℂ] H
open MeasureTheory
open scoped SchwartzMap LineDeriv ComplexConjugate ContDiff
variable {ι : Type*} [Fintype ι]
def profile (T : ι → ℝ → Op) (f : ι → GoT.Test) {R : ℝ} (p : 0 < R) (E : ℝ) : Op :=
  ∑ i, average U (T i E) (spread (f i) p)

def derivatives (f : ι → GoT.Test) (n : ℕ) := ∑ i, cost ((diff 0)^[n] (f i))

theorem derivatives_nonneg (f : ι → GoT.Test) (n : ℕ) : 0 ≤ derivatives f n :=
  Finset.sum_nonneg fun _ _ => cost_nonneg _

theorem profile_coherent {T : ι → ℝ → Op} (h : ∀ i, Compress (band U) (T i))
    (f : ι → GoT.Test) {R : ℝ} (p : 0 < R) :
    Compress (band U) (profile U T f p) := by
  intro x y s t
  simp only [profile,Finset.mul_sum,Finset.sum_mul,average_compressed,h _ _ _ s t]

omit [CompleteSpace H] in
theorem rise_sum (A : Op) (n : ℕ) (X : ι → Op) :
    rise A n (∑ i, X i) = ∑ i, rise A n (X i) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    have e : changeBy A (∑ i, X i) = ∑ i, changeBy A (X i) := by
      rw [changeBy,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
      rfl
    simp only [rise_succ,e,ih]

variable [Nonempty ι]

theorem profile_bound (sp : U.SpectrumIn forwardCone)
    {T : ι → ℝ → Op} (h : ∀ i, Compress (band U) (T i))
    (f : ι → GoT.Test) {R : ℝ} (p : 0 < R) {E : ℝ} (s : 0 < E) (n : ℕ) :
    ‖rise (momentum U E 0) n (profile U T f p E)‖ ≤
      derivatives f n * R^4 / R^n * height T E := by
  rw [profile,rise_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [derivatives,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [iterated U sp (h i E E s le_rfl) 0]
  refine (average_bound U _ _).trans ?_
  rw [scaled_cost]
  exact mul_le_mul_of_nonneg_left (le_height T i E)
    (div_nonneg (mul_nonneg (cost_nonneg _) (by positivity)) (by positivity))

theorem transfer (sp : U.SpectrumIn forwardCone)
    {T : ι → ℝ → Op} (h : ∀ i, Compress (band U) (T i))
    (f : ι → GoT.Test) {E L : ℝ} (p : 0 < E) (q : 0 < L) (n : ℕ) :
    TargetStressDecay.Test (band U) (profile U T f (div_pos q p)) (height T)
      (derivatives f 0) (2^n * derivatives f n) E L n := by
  apply by_derivatives U sp p q (profile_coherent U h f _)
  · simpa [rise] using profile_bound U sp h f (div_pos q p) p 0
  exact fun _ t => profile_bound U sp h f _ (p.trans_le t) n

end
end TargetStressTransfer

#print axioms TargetStressTransfer.profile
#print axioms TargetStressTransfer.derivatives
#print axioms TargetStressTransfer.derivatives_nonneg
#print axioms TargetStressTransfer.profile_coherent
#print axioms TargetStressTransfer.rise_sum
#print axioms TargetStressTransfer.profile_bound
#print axioms TargetStressTransfer.transfer
