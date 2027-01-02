import PrimitiveRatios.Path

/-! A transported block uses only paths passing the original cutoff and only tests the source at their actual targets. -/
namespace XuGap.PrimitiveRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open PatchGap (Plaquette oriented coord)
open AxialCopies (cell copied)
open PhysicalWindows (Coordinate)
open SourceWeights (Lift Row Output Proper Source block acts)
open scoped Matrix.Norms.Operator
variable {l m n cut r : ℕ} [NeZero l] [NeZero m] [NeZero n]
    {U V : Config n} {x y : Site n} {a b ρ Z δ σ : ℝ}

variable {ι : Type} [Fintype ι] {t : ι → Site n} {K : ι → List (Lift n)}
    (row : Row id x t K ρ Z)

omit [Fintype ι] in
theorem value {p : List (Lift n)} (fit : ∀ d ∈ p, d.fits id x y) (q : Within U V x cut)
    (i j : Fin 3) : SourceWeights.value p cut i j U = SourceWeights.value p cut i j V := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have f := fit _ (p.get_mem k)
  rw [Lift.value,Lift.value]
  split
  next h =>
    have e : (p.get k).start = x := f.1
    rw [e,travel q (Nat.cast_le.mpr (f.2.2.trans h))]
  rfl

include row in
theorem apply (q : Within U V x cut) (i : Fin 3) {f g : ι → Fin 3 → ℝ}
    (fg : ∀ k, acts (K k) cut → ∀ j, f k j = g k j) :
    block K cut i U f = block K cut i V g := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : acts (K k) cut
  · rw [value (row.ends k) q,fg k h j]
  rw [SourceWeights.absent h,SourceWeights.absent h,zero_mul,zero_mul]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.value
#print axioms XuGap.PrimitiveRatios.apply
