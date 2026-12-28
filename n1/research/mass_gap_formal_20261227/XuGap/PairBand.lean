import XuGap.PairCost

/-!
# Canonical product on integer bands from any uniformly bounded approximation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {e : GapScale} {C : ℝ} {m : ℕ} {b : ContDiffBump (0:ℝ)}

variable {r : ℕ} {M : ℝ} (a : PairCost S m C b r M)
    {I : Type} {l : Filter I} [l.NeBot] (W : I → PolynomialPair S e m C b)
    {D F : ℝ → H →L[ℂ] H}
    (hd : ∀ j : ℕ, Tendsto (fun i => (W i).left.corner e (1+(j:ℝ))) l
      (𝓝 (D (1+(j:ℝ)))))
    (hf : ∀ j : ℕ, Tendsto (fun i => (W i).right.corner e (1+(j:ℝ))) l
      (𝓝 (F (1+(j:ℝ)))))

include a hd hf in
theorem PairCost.band (j : ℕ) :
    Tendsto (fun i => ((W i).left.product (W i).right).corner e (1+(j:ℝ))) l
      (𝓝 (pairBand S e D F j)) ∧
    Tendsto (lowSequence S e D F j) atTop (𝓝 (pairBand S e D F j)) ∧
    ∀ k, dist (lowSequence S e D F j k) (pairBand S e D F j) ≤ M*(1+(j:ℝ))^r*(1/2)^k := by
  have hm := a.nonneg
  apply uniform_dyadic (B := fun i =>
    lowSequence S e ((W i).left.corner e) ((W i).right.corner e) j)
    (by positivity) (fun i => a.tail e (W i) j)
  intro k
  exact MatrixLimit.lowPair_limit S e (Y := fun i => (W i).left.corner e)
    (Z := fun i => (W i).right.corner e) (D := D) (F := F) hd hf (j+1) _

include a hd hf in
theorem PairCost.band_bound (j : ℕ) :
    ‖pairBand S e D F j‖ ≤ M*(1+(j:ℝ))^r :=
  le_of_tendsto (a.band W hd hf j).1.norm
    (Eventually.of_forall fun i => (a.growth e (W i)).poly j)

#print axioms XuGap.PairCost.band
#print axioms XuGap.PairCost.band_bound

end XuGap
