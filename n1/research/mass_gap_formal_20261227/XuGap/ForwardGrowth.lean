import XuGap.ForwardLimit

/-!
# A fixed polynomial order after a fixed boost

The finite constant may depend on the boost. It is used only to
prove covariance of the product by uniqueness of its limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable [CompleteSpace H] {U V : CoreField S.resolution.smooth} {K C : ℝ}
     {m : ℕ} (hk : 0 ≤ K) (h : EnergyLipschitz (A.momentum g⁻¹) K) (hb : K*c ≤ b)

theorem legCover {K : ℝ} {n : ℕ} (hn : K ≤ n) (j : ℕ) :
    K*(1+(j:ℝ)) ≤ 1+((n*(1+j):ℕ):ℝ) ∧
    1+((n*(1+j):ℕ):ℝ) ≤ (1+(n:ℝ))*(1+(j:ℝ)) := by
  push_cast
  constructor
  · exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 1+(j:ℝ))).trans
      (le_add_of_nonneg_left zero_le_one)
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

include hk h in
theorem LorentzAction.forward_growth {n : ℕ} (hn : K ≤ n)
    (hu : SliceGrowth (U.corner e) m C) :
    SliceGrowth (((A.symmetry g).map U).corner e) m (C*(1+(n:ℝ))^m) := by
  have hp := hu.nonneg
  refine ⟨by positivity,fun j => ?_⟩
  obtain ⟨h₁,h₂⟩ := legCover hn j
  rw [← A.forward_corner hk h h₁ e U,mul_assoc,← mul_pow]
  exact (A.block_cost g e _ _).trans
    ((hu.poly (n*(1+j))).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₂ m) hp))

#print axioms XuGap.legCover
#print axioms XuGap.LorentzAction.forward_growth

end XuGap
