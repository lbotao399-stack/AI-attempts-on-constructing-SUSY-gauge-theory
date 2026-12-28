import D4Bridge.RefinedBracket
import XuGap.FixedPrimitive
import XuGap.EvenWeight

/-! The same odd bound serves both supersymmetry variations. Fix the
power, growth constant, support radius and test before taking any energy
limit. The thresholds may depend on the particular pair of slices. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {u : WeylPair} {e : GapScale}
    {D : ℝ → H →L[ℂ] H}

def fineOdd (Z : ContinuumSector J Λ ι) : Prop :=
  ∀ (d : 𝓢(Momentum, ℂ)) (R : ℝ), 0 < R → (∀ k, d k ≠ 0 → ‖k‖ ≤ R) →
  ∀ (r : ℝ) (m : ℕ) (C : ℝ), ∃ B : ℝ, 0 ≤ B ∧
  ∀ (e : GapScale) (D Y : ℝ → H →L[ℂ] H),
    CoherentSlice J e D → CoherentSlice J e Y → SliceGrowth Y m C →
    SliceApprox Z e r true Y →
    (∀ E, 0 < E → E ≤ 1 → ∃ A : AdaptedBoost Z.action E,
      SliceTurn Z.action A.g e (boostFactor E (2+1/2)) D Y) →
    ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ E in 𝓝[>] (0:ℝ),
      ‖shellRead d (s*E) (sliceTranslate J e D E)‖ ≤ B * (s*E)^((7:ℝ)/2)

def fineEvenCost (J : JointSpectrum H) (e : GapScale) (D : ℝ → H →L[ℂ] H)
    (g : 𝓢(Momentum, ℂ)) (K : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ E in 𝓝[>] (0:ℝ),
    ‖shellRead g (s*E) (sliceTranslate J e D E)‖ ≤ K * E^(3:ℝ) * s^((5:ℝ)/2)

theorem fineEven_of_variations {g d : 𝓢(Momentum, ℂ)} {B : ℝ}
    (hu : spinRay u 0 = 1)
    (hd : ∀ k, d k * (⟪k,spinRay u⟫_ℝ : ℂ) = g k)
    (a : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ E in 𝓝[>] (0:ℝ),
      ‖shellRead d (s*E) (sliceTranslate J e (variationSlice (Z.columnQ e u) D) E)‖ ≤
        B * (s*E)^((7:ℝ)/2))
    (b : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ᶠ E in 𝓝[>] (0:ℝ),
      ‖shellRead d (s*E) (sliceTranslate J e (variationSlice (Z.columnBar e u) D) E)‖ ≤
        B * (s*E)^((7:ℝ)/2)) :
    fineEvenCost J e D g (4*B) := by
  intro s hs ht
  filter_upwards [self_mem_nhdsWithin,a s hs ht,b s hs ht] with E he ha hb
  exact refined_slice hu hd he hs ha hb

theorem fine_even_weight (r : fineOdd Z) {Y : GapScale → ℝ → H →L[ℂ] H}
    {χ : CompactTransfer} {R : ℝ} (p : TransferPatch χ (spinRay u) R)
    (hu : spinRay u 0 = 1) (h : EvenWeight Z 2 u Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e, fineEvenCost J e (Y e) χ.test K := by
  obtain ⟨d,hd,hg⟩ := patch_divide χ _ p.admissible
  obtain ⟨ρ,W,L,q,v⟩ := h
  obtain ⟨m,C,_,l⟩ := q.localize.promote v.localize
  obtain ⟨B,hB,b⟩ := r d R p.pos (fun k hk => p.bdd k (hg k hk)) ρ m C
  refine ⟨4*B,by positivity,fun e => ?_⟩
  obtain ⟨⟨a⟩,⟨f⟩⟩ := l e
  exact fineEven_of_variations (Z:=Z) hu hd
    (b e _ _ (q.compatible e) a.compatible a.growth a.approx.outer (q.turn e))
    (b e _ _ (v.compatible e) f.compatible f.growth f.approx.outer (v.turn e))

#print axioms XuGap.NativeSchwartz.fineOdd
#print axioms XuGap.NativeSchwartz.fineEvenCost
#print axioms XuGap.NativeSchwartz.fineEven_of_variations
#print axioms XuGap.NativeSchwartz.fine_even_weight
end XuGap.NativeSchwartz
