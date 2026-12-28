import XuGap.LowMatrix
import XuGap.PairIdentity

/-!
# Reading the two-site low transfer product as a finite sum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : JointSpectrum H) (e : GapScale)
  {D F : ℝ → H →L[ℂ] H}
  {I : Type} {l : Filter I} {Y Z : I → ℝ → H →L[ℂ] H}

def lowPair (D F : ℝ → H →L[ℂ] H) (n : ℕ) (K : ℝ) : H →L[ℂ] H :=
  ∑ j ∈ Finset.range n, ∑ l ∈ Finset.range (lowReach n K),
    lowMatrix S e D (timeDilate timeLow K) j l *
      (∑ k ∈ Finset.range n, lowMatrix S e F (timeDilate timeLow K) l k *
        (S.rescale e).resolution.band k)

omit [CompleteSpace H] in
theorem MatrixLimit.lowPair_limit (h : MatrixLimit Y D l) (g : MatrixLimit Z F l)
    (n : ℕ) (K : ℝ) :
    Tendsto (fun z => lowPair S e (Y z) (Z z) n K)
      l (𝓝 (lowPair S e D F n K)) := by
  apply tendsto_finset_sum
  intro j _
  apply tendsto_finset_sum
  intro l _
  exact (h.low S e _ _ _).mul
    (tendsto_finset_sum _ (fun k _ => (g.low S e _ _ _).mul_const _))

variable {S e} {C K : ℝ} {m : ℕ} {b : ContDiffBump (0:ℝ)}
    (W : PolynomialPair S e m C b)

theorem PolynomialPair.lowPair_apply (n : ℕ) (hk : 0 < K) (v : H) :
    (S.rescaledPieces e).read n (W.fields.word timeLow [false,true] K
      ((S.sliceIn e n).includeBand v)) =
      lowPair S e (W.left.corner e) (W.right.corner e) n K v := by
  let A := W.left.testField e W.first
  let B := W.right.testField e W.second
  have hs : A.Spectral := (polynomialOrbit e W.first).spectrum
  rw [W.expand,Module.End.mul_apply,EnergyPieces.read,LinearMap.sum_apply,lowPair,
    ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [A.finite_left hs hk (Finset.mem_range.mp hj),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [B.finite_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sum_apply]
  change timeBlock A _ _ _ _ = timeBlock A _ _ _ _
  congr 1
  apply Finset.sum_congr rfl
  intro k hk'
  have he : (S.rescaledPieces e).piece k ((S.sliceIn e n).includeBand v) =
      (S.rescale e).resolution.band k v :=
    ((S.rescale e).resolution.band_slice n k v).trans (if_pos (Finset.mem_range.mp hk'))
  rw [he,ContinuousLinearMap.mul_apply]
  rfl

#print axioms XuGap.MatrixLimit.lowPair_limit
#print axioms XuGap.PolynomialPair.lowPair_apply

end XuGap
