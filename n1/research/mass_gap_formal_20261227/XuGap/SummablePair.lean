import XuGap.LowBilinear

/-!
# Passage to bilinear equal-time products

The argument extends from definite parities to finite sums with
arbitrary parity without imposing an exchange sign on the sum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

def PairSummable (S : JointSpectrum H) (e : GapScale) (D F : ℝ → H →L[ℂ] H) : Prop :=
  ∀ j, Tendsto (lowSequence S e D F j) atTop (𝓝 (pairBand S e D F j))

variable (h : PairSummable S e D F)

include h in
theorem PairSummable.series : PairSeries S e D F := by
  intro c _
  have hp : Tendsto (fun _ : ℕ => S.cut (c*e)) atTop (𝓝 (S.cut (c*e))) := tendsto_const_nhds
  exact (hp.mul (h ⌊c⌋₊)).mul hp

include h in
theorem PairSummable.add_left (g : PairSummable S e Q F) :
    PairSummable S e (D+Q) F ∧
      pairSlice S e (D+Q) F = pairSlice S e D F + pairSlice S e Q F := by
  have ht (j : ℕ) : Tendsto (lowSequence S e (D+Q) F j) atTop
      (𝓝 (pairBand S e D F j + pairBand S e Q F j)) :=
    ((h j).add (g j)).congr' (Eventually.of_forall fun k => (lowPair_add_left S e _ _).symm)
  have he (j : ℕ) : pairBand S e (D+Q) F j = pairBand S e D F j + pairBand S e Q F j :=
    (ht j).limUnder_eq
  refine ⟨fun j => by rw [he]; exact ht j,?_⟩
  funext c
  simp only [pairSlice,he,compressed,Pi.add_apply,mul_add,add_mul]

include h in
theorem PairSummable.add_right (g : PairSummable S e D Q) :
    PairSummable S e D (F+Q) ∧
      pairSlice S e D (F+Q) = pairSlice S e D F + pairSlice S e D Q := by
  have ht (j : ℕ) : Tendsto (lowSequence S e D (F+Q) j) atTop
      (𝓝 (pairBand S e D F j + pairBand S e D Q j)) :=
    ((h j).add (g j)).congr' (Eventually.of_forall fun k => (lowPair_add_right S e _ _).symm)
  have he (j : ℕ) : pairBand S e D (F+Q) j = pairBand S e D F j + pairBand S e D Q j :=
    (ht j).limUnder_eq
  refine ⟨fun j => by rw [he]; exact ht j,?_⟩
  funext c
  simp only [pairSlice,he,compressed,Pi.add_apply,mul_add,add_mul]

#print axioms XuGap.PairSummable.series
#print axioms XuGap.PairSummable.add_left
#print axioms XuGap.PairSummable.add_right

end XuGap
