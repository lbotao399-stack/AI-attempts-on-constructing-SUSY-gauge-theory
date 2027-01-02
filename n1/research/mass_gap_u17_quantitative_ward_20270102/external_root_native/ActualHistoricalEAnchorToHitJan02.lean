import ActualHistoricalEAnchorWeightedRootJan02

/-! Exact E chosen-anchor to support hit conversion only by
an actual spare cover exponent and the genuine placement
distance. K uses its separate original hit norm. Native source
candidate; no extra support hit is silently charged to the
old E anchor measurement. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{E K Mark:Type}[DecidableEq E][DecidableEq K]
  [Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local notation "Key" => E⊕K
variable {SiteKey:Type}[DecidableEq SiteKey][Fintype SiteKey]
variable (cap:Key→Finset Mark→Basis→ℝ)(anchor:E→SiteKey)
variable (labels:Finset E)(X:E→Finset SiteKey)(ncover:E→ℝ)
variable (far:SiteKey→Basis→ℝ)(h:ℝ)(I:Finset Mark)
local notation "w" e=>actualHistoricalEWeightedPriorAtJan02 cap anchor ncover far h I e
local notation "aNorm" r=>actualHistoricalEAnchorNormJan02 cap anchor labels r ncover far h I

def actualHistoricalEReducedHitNormJan02(root:SiteKey)(delta:ℝ):ℝ:=
  ∑e∈labels.filter (fun e=>root∈X e),
    Real.exp (-delta*ncover e)*w e

theorem actualHistoricalEReducedHitPlacementBoundJan02(root:SiteKey)(delta eta:ℝ)
    (weight:SiteKey→ℝ)
    (hh:0≤h)(hc:∀e A,0≤cap (.inl e) I A)
    (hw:∀r,0≤weight r)
    (hPlace:∀e∈labels,root∈X e→Real.exp (-delta*ncover e)≤weight (anchor e))
    (hEta:∀r:SiteKey,aNorm r≤eta):
    actualHistoricalEReducedHitNormJan02 cap anchor labels X ncover far h I root delta≤
      eta*∑r:SiteKey,weight r:=by
  classical
  have hnon:∀e,0≤w e:=by
    intro e
    unfold actualHistoricalEWeightedPriorAtJan02
    apply mul_nonneg (Real.exp_nonneg _)
    apply Finset.sum_nonneg
    intro A _
    exact mul_nonneg (mul_nonneg (pow_nonneg hh _) (sq_nonneg _)) (hc e A)
  unfold actualHistoricalEReducedHitNormJan02
  calc
    _≤∑e∈labels.filter (fun e=>root∈X e),weight (anchor e)*w e:=by
      apply Finset.sum_le_sum
      intro e he
      obtain ⟨hel,hx⟩:=Finset.mem_filter.mp he
      exact mul_le_mul_of_nonneg_right (hPlace e hel hx) (hnon e)
    _≤∑e∈labels,weight (anchor e)*w e:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _=>mul_nonneg (hw _) (hnon e))
    _≤eta*∑r:SiteKey,weight r:=
      actualHistoricalEWeightedAnchorTotalBoundJan02 cap anchor labels ncover far h I weight eta hw hEta

/-- The exact connected-cover diameter controls placement of
an old anchor relative to the requested hit. For the literal
periodic maximum metric use Cb=(2*b+1), d=dist(root,anchor),
n=n_b(X). This scalar theorem is the only exponential loss;
the genuine finite periodic shell bound is summed separately. -/
theorem actualHistoricalEAnchorPlacementFromCoverJan02
    (delta Cb n d:ℝ)(hdelta:0≤delta)(hCb:0<Cb)
    (hDist:d≤Cb*n):
    Real.exp (-delta*n)≤Real.exp (-delta*(d/Cb)):=by
  apply Real.exp_le_exp.mpr
  have h:= (div_le_iff₀ hCb).mpr (by simpa [mul_comm] using hDist)
  exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hdelta)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualHistoricalEReducedHitPlacementBoundJan02
#print axioms Step17Source.Occupied.Marked.actualHistoricalEAnchorPlacementFromCoverJan02
