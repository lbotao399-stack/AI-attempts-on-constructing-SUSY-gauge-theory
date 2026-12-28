import XuGap.PairBand

/-!
# Real energy compressions of the separated product
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {e : GapScale} {C : ℝ} {m : ℕ} {b : ContDiffBump (0:ℝ)}

theorem CoreField.corner_nested (A : CoreField S.resolution.smooth) (e : GapScale)
    {c d : ℝ} (h : c ≤ d) :
    compressed (S.cut (c*e)) (A.corner e d) = A.corner e c := by
  have he := mul_le_mul_of_nonneg_right h e.property.1.le
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [compressed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← (S.cut_band _).hermitian,A.corner_value,A.corner_value,
    S.include_twice he,S.include_twice he]

def pairSlice (S : JointSpectrum H) (e : GapScale) (D F : ℝ → H →L[ℂ] H) (d : ℝ) :=
  compressed (S.cut (d*e)) (pairBand S e D F ⌊d⌋₊)

variable {r : ℕ} {M : ℝ} (a : PairCost S m C b r M)
    {I : Type} {l : Filter I} [l.NeBot] (W : I → PolynomialPair S e m C b)
    {D F : ℝ → H →L[ℂ] H}
    (hd : ∀ j : ℕ, Tendsto (fun i => (W i).left.corner e (1+(j:ℝ))) l
      (𝓝 (D (1+(j:ℝ)))))
    (hf : ∀ j : ℕ, Tendsto (fun i => (W i).right.corner e (1+(j:ℝ))) l
      (𝓝 (F (1+(j:ℝ)))))

include a hd hf in
theorem PairCost.corner_limit (d : ℝ) :
    Tendsto (fun i => ((W i).left.product (W i).right).corner e d) l
      (𝓝 (pairSlice S e D F d)) := by
  have ht := (a.band W hd hf ⌊d⌋₊).1
  have hc : d ≤ 1+↑⌊d⌋₊ := by linarith [Nat.lt_floor_add_one d]
  have hp : Tendsto (fun _ : I => S.cut (d*e)) l (𝓝 (S.cut (d*e))) := tendsto_const_nhds
  exact ((hp.mul ht).mul hp).congr'
    (Eventually.of_forall fun i => ((W i).left.product (W i).right).corner_nested e hc)

include a hd hf in
theorem PairCost.slice_band (j : ℕ) :
    pairSlice S e D F (1+(j:ℝ)) = pairBand S e D F j :=
  tendsto_nhds_unique (a.corner_limit W hd hf _) (a.band W hd hf j).1

include a hd hf in
theorem PairCost.slice_bound :
    SliceGrowth (pairSlice S e D F) r M := by
  refine ⟨a.nonneg,fun j => ?_⟩
  rw [a.slice_band W hd hf]
  exact a.band_bound W hd hf j

#print axioms XuGap.CoreField.corner_nested
#print axioms XuGap.PairCost.corner_limit
#print axioms XuGap.PairCost.slice_band
#print axioms XuGap.PairCost.slice_bound

end XuGap
