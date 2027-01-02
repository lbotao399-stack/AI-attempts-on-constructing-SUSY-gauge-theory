import ActualHistoricalCoverInflationJan02
import ActualIntrinsicEmittedBadSupportJan02

/-! The outgoing support of a live actual coefficient is covered by
the literal b-ball inflation. Malformed static potential labels are
not removed from the population: their exact zero coefficient pays
zero. For K/hit rooting the new root may lie outside old X, and one
must pay a genuine old-root neighbor sum. Regular stored anchor
remains an original root in X, with no such placement factor. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "NS"=>NativeSite n
variable (b H:ℕ)(A:ℝ)(hA:0≤A)
variable (X Y:Finset NS)
variable (hHalo:∀y∈Y,∃x∈X,nativeSupDist x y≤H*b)
local notation "CH"=>(2*H+3)^4

/-- Same original exponential cover weight with the exact constant
paid at the pre-L choice. No change of the original ball radius. -/
theorem actualIntrinsicEmittedCoverWeightLeJan02:
    Real.exp (A*actualHistoricalCoverNumberJan02 b Y)≤
      Real.exp ((A*(CH:ℝ))*actualHistoricalCoverNumberJan02 b X):=by
  apply Real.exp_le_exp.mpr
  have h:=actualHistoricalCoverInflationJan02 H b X Y hHalo
  have hr:(actualHistoricalCoverNumberJan02 b Y:ℝ)≤
      (CH:ℝ)*(actualHistoricalCoverNumberJan02 b X:ℝ):=by exact_mod_cast h
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left hr hA

variable (ρ:ℝ)(hρ:0≤ρ)(d:ℕ)(c:ℂ)
def actualIntrinsicOldOutgoingRootPriceJan02(root:NS):ℝ:=
  if root∈X then Real.exp ((A*(CH:ℝ))*actualHistoricalCoverNumberJan02 b X)*
    ρ^d*‖c‖ else 0

def actualIntrinsicNewOutgoingRootPriceJan02(root:NS):ℝ:=
  if root∈Y then Real.exp (A*actualHistoricalCoverNumberJan02 b Y)*ρ^d*‖c‖ else 0

theorem actualIntrinsicOldOutgoingRootPriceNonnegJan02(root:NS):
    0≤actualIntrinsicOldOutgoingRootPriceJan02 b H A X ρ d c root:=by
  unfold actualIntrinsicOldOutgoingRootPriceJan02
  split
  · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hρ _)) (norm_nonneg _)
  · rfl

/-- An unchanged original stored E/K coefficient anchor has no hit
placement factor. The outgoing support weight alone increases. -/
theorem actualIntrinsicEmittedAnchorPriceLeJan02(root:NS)(hr:root∈X):
    actualIntrinsicNewOutgoingRootPriceJan02 b A Y ρ d c root≤
      actualIntrinsicOldOutgoingRootPriceJan02 b H A X ρ d c root:=by
  unfold actualIntrinsicNewOutgoingRootPriceJan02 actualIntrinsicOldOutgoingRootPriceJan02
  rw [if_pos hr]
  split
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (actualIntrinsicEmittedCoverWeightLeJan02 b H A hA X Y hHalo)
        (pow_nonneg hρ _)) (norm_nonneg _)
  · exact mul_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hρ _)) (norm_nonneg _)

/-- Genuine new hit at an outgoing read site is charged to one old
root inside the original component. The proof bounds by the whole
finite neighbor sum only once; no number of Bad hits multiplies c. -/
theorem actualIntrinsicEmittedHitPriceLeJan02(root:NS):
    actualIntrinsicNewOutgoingRootPriceJan02 b A Y ρ d c root≤
      ∑z∈Finset.univ.filter (fun z:NS=>nativeSupDist z root≤H*b),
        actualIntrinsicOldOutgoingRootPriceJan02 b H A X ρ d c z:=by
  classical
  by_cases hr:root∈Y
  · obtain ⟨z,hz,hd⟩:=hHalo root hr
    have he:actualIntrinsicNewOutgoingRootPriceJan02 b A Y ρ d c root≤
        actualIntrinsicOldOutgoingRootPriceJan02 b H A X ρ d c z:=by
      unfold actualIntrinsicNewOutgoingRootPriceJan02 actualIntrinsicOldOutgoingRootPriceJan02
      rw [if_pos hr,if_pos hz]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (actualIntrinsicEmittedCoverWeightLeJan02 b H A hA X Y hHalo)
          (pow_nonneg hρ _)) (norm_nonneg _)
    exact he.trans (Finset.single_le_sum
      (fun i hi=>actualIntrinsicOldOutgoingRootPriceNonnegJan02 b H A X ρ hρ d c i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩))
  · unfold actualIntrinsicNewOutgoingRootPriceJan02
    rw [if_neg hr]
    exact Finset.sum_nonneg fun z _=>
      actualIntrinsicOldOutgoingRootPriceNonnegJan02 b H A X ρ hρ d c z

/-- Zero-safe proof on the fixed potential roster: geometry need only
be justified for a genuinely nonzero actual integrated coefficient.
All malformed labels remain in the literal finite sum. -/
theorem actualIntrinsicEmittedHitPriceZeroSafeJan02
    (hLive:c≠0→∀y∈Y,∃x∈X,nativeSupDist x y≤H*b)(root:NS):
    actualIntrinsicNewOutgoingRootPriceJan02 b A Y ρ d c root≤
      ∑z∈Finset.univ.filter (fun z:NS=>nativeSupDist z root≤H*b),
        actualIntrinsicOldOutgoingRootPriceJan02 b H A X ρ d c z:=by
  by_cases hc:c=0
  · simp [actualIntrinsicNewOutgoingRootPriceJan02,actualIntrinsicOldOutgoingRootPriceJan02,hc]
  · exact actualIntrinsicEmittedHitPriceLeJan02 b H A hA X Y (hLive hc) ρ hρ d c root

end
end Step17Source.Occupied.Marked
