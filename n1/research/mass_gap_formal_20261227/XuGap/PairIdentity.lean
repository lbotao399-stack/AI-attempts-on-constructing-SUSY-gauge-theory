import XuGap.PolynomialPair

/-!
# The equal-time limit of two actual polynomials

The strong limit is taken separately on both input vectors. No
operator norm continuity of an unbounded polynomial is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {e : GapScale} {C : ℝ} {m : ℕ} {b : ContDiffBump (0:ℝ)}

variable (W : PolynomialPair S e m C b)

theorem PolynomialPair.means (n : ℕ) (u v : H) (K : ℝ) :
    ⟪u,(S.rescaledPieces e).read n (W.fields.word timeLow [false,true] K
      ((S.sliceIn e n).includeBand v))⟫_ℂ =
      ⟪∑ j ∈ Finset.range n, W.left.intervalBack e j u (timeDilate timeLow K),
        ∑ j ∈ Finset.range n, W.right.intervalMean e j v (timeDilate timeLow K)⟫_ℂ := by
  rw [JointSpectrum.slice_reading,W.expand,S.sliceIn_sum,S.sliceIn_sum]
  simp only [map_sum,Submodule.coe_sum,sum_inner,inner_sum,CoreField.test_pair]

theorem PolynomialPair.limit (n : ℕ) (u v : H) :
    Tendsto (fun k : ℕ => ⟪u,(S.rescaledPieces e).read n
      (W.fields.word timeLow [false,true] (2^k) ((S.sliceIn e n).includeBand v))⟫_ℂ)
      atTop (𝓝 ⟪((S.sliceIn e n).includeBand u : H),
        ((W.left.product W.right).act ((S.sliceIn e n).includeBand v) : H)⟫_ℂ) := by
  have h := (tendsto_finset_sum (Finset.range n) fun j _ =>
    W.left.intervalBack_limit e j u).inner (𝕜 := ℂ)
      (tendsto_finset_sum (Finset.range n) fun j _ => W.right.intervalMean_limit e j v)
  have he := W.left.reverse.formal ((S.sliceIn e n).includeBand u)
    (W.right.act ((S.sliceIn e n).includeBand v))
  change Tendsto _ _ (𝓝 ⟪((S.sliceIn e n).includeBand u : H),
    (W.left.reverse.back (W.right.act ((S.sliceIn e n).includeBand v)) : H)⟫_ℂ)
  rw [← he]
  simp_rw [W.means]
  simp only [S.sliceIn_sum,map_sum,Submodule.coe_sum]
  exact h

theorem PolynomialPair.identify (j : ℕ) {U : H →L[ℂ] H}
    (hu : W.fields.AtTimeZero [false,true] (S.sliceIn e (j+1)) U) :
    U = (W.left.product W.right).corner e (1+(j:ℝ)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [CoreField.corner_value,← S.sliceIn_value e j u,← S.sliceIn_value e j v]
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (hu v))
    ((tendsto_add_atTop_iff_nat (firstShell (j+1))).mpr (W.limit (j+1) u v))

#print axioms XuGap.PolynomialPair.means
#print axioms XuGap.PolynomialPair.limit
#print axioms XuGap.PolynomialPair.identify

end XuGap
