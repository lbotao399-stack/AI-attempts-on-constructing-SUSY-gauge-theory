import ActualIntrinsicPhysicalRatioDecodeJan02
import ActualIntrinsicHeldClassLiftReplayJan02
import ActualCrossPrimaryRatioReplayJan02

/-! Actual original ratio label reentry from the full selected
class's stored ordered endpoint tuple to canonical saturated
Used. The physical label is computed, not matched by an
arbitrary equal ratio coefficient. Repeated endpoints and
all intermediate positions survive. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N:ℕ+}{I J RR:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J][Fintype RR]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "Col"=>Link N.val×Fin 3
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (B:ActualOrdinaryHeldPhysicalCoordinates N J RR)
variable (j:B.used↪A.used)
variable (hloc:∀i,(A.w.loc (j i).val)=(B.w.loc i.val))
variable (q:RatioLabel Col A.used)
local notation "physical"=>actualIntrinsicRatioPhysicalJan02 A q
variable (h:∀c∈ratioEndpoints physical,c∈Set.range (actualOldRatioUsedLoc432 B))
local notation "localQ"=>actualIntrinsicRatioLabelJan02 B physical h
variable (z:A.used→ℝ)(u:B.used→ℝ)(hz:∀i,z (j i)=u i)

/-- Same full ordered reads; not merely equal sets. -/
theorem actualIntrinsicRatioClassPhysicalReadsJan02:
    ratioFullReads (actualOldRatioUsedLoc432 A) q=
      ratioFullReads (actualOldRatioUsedLoc432 B) localQ:=by
  cases q <;> simp [actualIntrinsicRatioPhysicalJan02,actualIntrinsicRatioLabelJan02,
    actualIntrinsicRatioInverse_locJan02,ratioFullReads]

/-- The two actual endpoint lists are transported by the
physical link/color injection. In particular squared one
endpoint appears TWICE in both actual monomials. -/
theorem actualIntrinsicRatioClassEndpointsReplayJan02:
    ((ratioEndpoints q).map fun i=>(z i:ℂ))=
      ((ratioEndpoints localQ).map fun i=>(u i:ℂ)):=by
  have hEndpoint:∀i:A.used,∀h0:actualOldRatioUsedLoc432 A i∈Set.range (actualOldRatioUsedLoc432 B),
      z i=u (actualIntrinsicRatioInverseJan02 B (actualOldRatioUsedLoc432 A i) h0):=by
    intro i h0
    let b:=actualIntrinsicRatioInverseJan02 B (actualOldRatioUsedLoc432 A i) h0
    have he:j b=i:=by
      apply (actualOldRatioUsedLoc432 A).injective
      exact (hloc b).trans (actualIntrinsicRatioInverse_locJan02 B _ h0)
    rw [←hz b,he]
  cases q <;> simp [actualIntrinsicRatioPhysicalJan02,actualIntrinsicRatioLabelJan02,
    ratioEndpoints,hEndpoint]

end
end Step17Source.Occupied.Marked
