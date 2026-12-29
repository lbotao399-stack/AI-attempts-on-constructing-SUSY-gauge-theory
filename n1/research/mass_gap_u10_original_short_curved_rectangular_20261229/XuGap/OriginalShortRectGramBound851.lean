import XuGap.OriginalShortWeightedRect851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped Matrix
open Matrix
variable {X I J:Type} [PseudoMetricSpace X] [Fintype I] [Fintype J]
 (xi:I→X)(xj:J→X)(ρ:ℝ)
theorem originalShortWeightedNeg851 (A:Matrix I J ℂ)(a:ℝ)
    (h:originalShortWeightedRows851 xi xj ρ A a):originalShortWeightedRows851 xi xj ρ (-A) a:=by
  simpa [originalShortWeightedRows851] using h
theorem originalShortWeightedMono851 (A:Matrix I J ℂ)(a b:ℝ)(h:originalShortWeightedRows851 xi xj ρ A a)(hab:a≤b):
    originalShortWeightedRows851 xi xj ρ A b:=⟨fun i=>(h.1 i).trans hab,fun j=>(h.2 j).trans hab⟩
variable (hρ:0≤ρ) (A A0:Matrix I J ℂ)(a δ:ℝ)(ha0:0≤a)(hδ:0≤δ)
 (hA:originalShortWeightedRows851 xi xj ρ A a)(hA0:originalShortWeightedRows851 xi xj ρ A0 a)
 (hDiff:originalShortWeightedRows851 xi xj ρ (A-A0) δ)
include hρ ha0 hδ hA hA0 hDiff in
/-- True Gram difference on the fixed target measured from the same
original two actual rectangular frames. The cost is 2aδ, not a
configuration-volume factor or independent pole subtraction. -/
theorem originalShortRectGramBound851:
    originalShortWeightedRows851 xi xi ρ (A*Aᴴ-A0*A0ᴴ) (2*a*δ):=by
  have hDA:originalShortWeightedRows851 xj xi ρ (Aᴴ-A0ᴴ) δ:=by
    simpa [Matrix.conjTranspose_sub] using originalShortWeightedAdj851 xi xj ρ (A-A0) δ hDiff
  have h1:=originalShortWeightedMul851 xi xj xi ρ hρ (A-A0) Aᴴ δ a hDiff
    (originalShortWeightedAdj851 xi xj ρ A a hA) hδ ha0
  have h2:=originalShortWeightedMul851 xi xj xi ρ hρ A0 (Aᴴ-A0ᴴ) a δ hA0 hDA ha0 hδ
  have hh:=originalShortWeightedAdd851 xi xi ρ _ _ _ _ h1 h2
  rw [originalShortRectGramDiff851 A A0]
  convert hh using 1
  ring
variable [DecidableEq I] (U U0:Matrix I I ℂ)(b:ℝ)(hb0:0≤b)
 (hU:originalShortWeightedRows851 xi xi ρ U b)(hU0:originalShortWeightedRows851 xi xi ρ U0 b)
 (hUG:U*(A*Aᴴ)=1)(hG0U0:(A0*A0ᴴ)*U0=1)
include hρ ha0 hδ hA hA0 hDiff hb0 hU hU0 hUG hG0U0 in
/-- The two inverse matrices belong to the same fixed target Gram,
so the literal resolvent identity gives the original uniform row
budget for their difference. -/
theorem originalShortRectInvBound851:
    originalShortWeightedRows851 xi xi ρ (U-U0) (2*a*δ*b^2):=by
  have hG:=originalShortRectGramBound851 xi xj ρ hρ A A0 a δ ha0 hδ hA hA0 hDiff
  have hN:originalShortWeightedRows851 xi xi ρ (A0*A0ᴴ-A*Aᴴ) (2*a*δ):=by
    simpa only [neg_sub] using originalShortWeightedNeg851 xi xi ρ (A*Aᴴ-A0*A0ᴴ) _ hG
  rw [originalShortRectInvDiff851 _ _ U U0 hUG hG0U0]
  have h1:=originalShortWeightedMul851 xi xi xi ρ hρ U _ b _ hU hN hb0 (by positivity)
  have hh:=originalShortWeightedMul851 xi xi xi ρ hρ _ U0 _ b h1 hU0 (by positivity) hb0
  convert hh using 1
  ring
include hρ ha0 hδ hA hA0 hDiff hb0 hU hU0 hUG hG0U0 in
/-- Actual ambient embedded compressed inverse difference is paid by
one changed row or one changed fixed Gram inverse. -/
theorem originalShortRectCompBound851:
    originalShortWeightedRows851 xj xi ρ (Aᴴ*U-A0ᴴ*U0) (δ*b+2*a^2*δ*b^2):=by
  have hD:=originalShortRectInvBound851 xi xj ρ hρ A A0 a δ ha0 hδ hA hA0 hDiff U U0 b hb0 hU hU0 hUG hG0U0
  have hDA:originalShortWeightedRows851 xj xi ρ (Aᴴ-A0ᴴ) δ:=by
    simpa [Matrix.conjTranspose_sub] using originalShortWeightedAdj851 xi xj ρ (A-A0) δ hDiff
  have h1:=originalShortWeightedMul851 xj xi xi ρ hρ (Aᴴ-A0ᴴ) U δ b hDA hU hδ hb0
  have h2:=originalShortWeightedMul851 xj xi xi ρ hρ A0ᴴ (U-U0) a _
    (originalShortWeightedAdj851 xi xj ρ A0 a hA0) hD ha0 (by positivity)
  rw [originalShortRectCompDiff851 A A0 U U0]
  have hh:=originalShortWeightedAdd851 xj xi ρ _ _ _ _ h1 h2
  convert hh using 1
  ring
#print axioms originalShortRectGramBound851
#print axioms originalShortRectInvBound851
#print axioms originalShortRectCompBound851
end
end XuGap.NativeSchwartz
