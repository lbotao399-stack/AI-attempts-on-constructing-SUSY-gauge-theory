import XuGap.LowPair
import XuGap.UniformDyadic

/-!
# Uniform control over the whole class of separated polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {e : GapScale} {C : ℝ} {m : ℕ} {b : ContDiffBump (0:ℝ)}

def lowSequence (S : JointSpectrum H) (e : GapScale) (D F : ℝ → H →L[ℂ] H)
    (j k : ℕ) :=
  lowPair S e D F (j+1) (2^(k+firstShell (j+1)))

def pairBand (S : JointSpectrum H) (e : GapScale) (D F : ℝ → H →L[ℂ] H)
    (j : ℕ) :=
  limUnder atTop (lowSequence S e D F j)

structure PairCost (S : JointSpectrum H) (m : ℕ) (C : ℝ) (b : ContDiffBump (0:ℝ))
    (r : ℕ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  growth : ∀ e, ∀ W : PolynomialPair S e m C b,
    SliceGrowth ((W.left.product W.right).corner e) r M
  tail : ∀ e, ∀ W : PolynomialPair S e m C b, ∀ j k,
    dist (lowSequence S e (W.left.corner e) (W.right.corner e) j k)
      ((W.left.product W.right).corner e (1+(j:ℝ))) ≤ M*(1+(j:ℝ))^r*(1/2)^k

theorem pairCost_exists (S : JointSpectrum H) (m : ℕ) (b : ContDiffBump (0:ℝ))
    (hc : 0 ≤ C) : ∃ r M, PairCost S m C b r M := by
  let I := Σ e : GapScale, PolynomialPair S e m C b
  obtain ⟨r,M,hm,h⟩ := SeparatedFields.bound (E := fun i : I => S.rescaledPieces i.1)
    (fun i => i.2.fields) hc [false,true] (by decide)
  have hp (j : ℕ) : M*(1+↑(j+1:ℕ))^r ≤ M*2^r*(1+(j:ℝ))^r := by
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _) hm
  refine ⟨r,M*2^r,by positivity,fun e W => ⟨by positivity,fun j => ?_⟩,fun e W j k => ?_⟩
  · obtain ⟨U,hu,ht⟩ := h ⟨e,W⟩ (j+1) (S.sliceIn e (j+1))
    rw [← W.identify j (W.fields.zero_of_tail _ _ U _ ht)]
    exact hu.trans (hp j)
  obtain ⟨U,_,ht⟩ := h ⟨e,W⟩ (j+1) (S.sliceIn e (j+1))
  have he := W.identify j (W.fields.zero_of_tail _ _ U _ ht)
  rw [← he,dist_eq_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp j) (by positivity : 0 ≤ ((1:ℝ)/2)^k))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.sub_apply,lowSequence,← W.lowPair_apply _ (by positivity)]
  exact ht k v

#print axioms XuGap.pairCost_exists

end XuGap
