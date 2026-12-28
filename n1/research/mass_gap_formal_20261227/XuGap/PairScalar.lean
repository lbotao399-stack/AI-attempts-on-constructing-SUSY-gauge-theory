import XuGap.SummablePair

/-!
# Transporting coefficients through the transfer limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {e : GapScale} {Q R : ℝ → H →L[ℂ] H}
    {D F : ℝ → H →L[ℂ] H} {p q : Bool}

variable (h : PairSummable S e D F)

include h in
theorem PairSummable.scale_left (z : ℂ) :
    PairSummable S e (z • D) F ∧
      pairSlice S e (z • D) F = z • pairSlice S e D F := by
  have ht (j : ℕ) : Tendsto (lowSequence S e (z • D) F j) atTop
      (𝓝 (z • pairBand S e D F j)) :=
    ((h j).const_smul z).congr' (Eventually.of_forall fun k => (lowPair_scale_left S e _ _ z).symm)
  have he (j : ℕ) : pairBand S e (z • D) F j = z • pairBand S e D F j := (ht j).limUnder_eq
  refine ⟨fun j => by rw [he]; exact ht j,?_⟩
  funext c
  simp only [pairSlice,he,compressed,Pi.smul_apply,mul_smul_comm,smul_mul_assoc]

include h in
theorem PairSummable.scale_right (z : ℂ) :
    PairSummable S e D (z • F) ∧
      pairSlice S e D (z • F) = z • pairSlice S e D F := by
  have ht (j : ℕ) : Tendsto (lowSequence S e D (z • F) j) atTop
      (𝓝 (z • pairBand S e D F j)) :=
    ((h j).const_smul z).congr' (Eventually.of_forall fun k => (lowPair_scale_right S e _ _ z).symm)
  have he (j : ℕ) : pairBand S e D (z • F) j = z • pairBand S e D F j := (ht j).limUnder_eq
  refine ⟨fun j => by rw [he]; exact ht j,?_⟩
  funext c
  simp only [pairSlice,he,compressed,Pi.smul_apply,mul_smul_comm,smul_mul_assoc]

include h in
theorem PairSummable.congr (a : ∀ b : ℝ, 0 < b → D b = Q b)
    (u : ∀ b : ℝ, 0 < b → F b = R b) :
    PairSummable S e Q R ∧ pairSlice S e D F = pairSlice S e Q R := by
  have ha (j : ℕ) := a (1+(j:ℝ)) (by positivity)
  have hu (j : ℕ) := u (1+(j:ℝ)) (by positivity)
  have hl : lowSequence S e D F = lowSequence S e Q R :=
    funext fun j => funext fun k => lowPair_congr S e _ _ ha hu
  have he : pairBand S e D F = pairBand S e Q R := by funext j; rw [pairBand,hl]; rfl
  unfold PairSummable at h
  rw [hl,he] at h
  exact ⟨h,by funext c; rw [pairSlice,he]; rfl⟩

#print axioms XuGap.PairSummable.scale_left
#print axioms XuGap.PairSummable.scale_right
#print axioms XuGap.PairSummable.congr

end XuGap
