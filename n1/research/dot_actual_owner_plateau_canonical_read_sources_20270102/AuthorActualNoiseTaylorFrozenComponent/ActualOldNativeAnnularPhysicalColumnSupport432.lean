import ActualOldNativeAnnularSignedReadRestriction432
import ActualOldNativeSignedAffineCoordinateInverse432
/-! Literal signed physical affine column outside a true signed
potential read set. The inverse stored-link map is used exactly
once and the full color sum is zero by its original column
support. No inference from evaluated numerical nonzero sets. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAnnularPhysicalColumnOutside432
    (U:Config n)(h:ActualOldNativeAffineChannel432)(E:Finset (Link n))
    (D:(Link n×Fin 3)→ℝ)(hD:∀p,p.1∉E→D p=0)
    (q:Link n×Fin 3)(hq:q.1∉actualOldNativeAnnularPhysicalReadSet432 h E):
    actualOldNativeAffinePhysicalColumn432 U h D q=0:=by
  classical
  let old:=actualOldNativeAffineSignedStoredInv432 h q.1
  have ho:old∉E:=by
    intro hm
    apply hq
    exact Finset.mem_image.mpr ⟨old,hm,actualOldNativeAffineSignedStoredInvRight432 h q.1⟩
  change (∑d:Fin 3,(if h.2 old.2 then (if d=q.2 then (1:ℝ) else 0)
    else -adjColor ((U q.1)⁻¹) d q.2)*D (old,d))=0
  apply Finset.sum_eq_zero
  intro d _
  rw [hD (old,d) ho,mul_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularPhysicalColumnOutside432
