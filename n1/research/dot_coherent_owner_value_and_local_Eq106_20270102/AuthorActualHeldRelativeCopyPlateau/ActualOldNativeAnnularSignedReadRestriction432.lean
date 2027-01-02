import ActualOldNativeOrderedReadRestriction432
import ActualOldNativeSignedInputInsertion432
import ActualOldNativeSignedAffineCoordinateInverse432
/-! A local actual annular arc is clipped only in its direction,
outside the complete signed physical read set. Negative stored
predecessors are mapped by the literal affine channel; equality
of the original affine contraction requires its true zero outside
the structural potential, not a guessed support of evaluated rows. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldNativeAnnularPhysicalReadSet432
    (h:ActualOldNativeAffineChannel432)(E:Finset (Link n)):Finset (Link n):=
  E.image (actualOldNativeAffineSignedStored432 h)

theorem actualOldNativeAnnularSignedReadEq432
    (U V:Config n)(h:ActualOldNativeAffineChannel432)(E:Finset (Link n))
    (he:∀e∈actualOldNativeAnnularPhysicalReadSet432 h E,U e=V e):
    ∀e∈E,actualOldNativeAffineSignedField432 U h e=actualOldNativeAffineSignedField432 V h e:=by
  intro e hm
  have hr:U (actualOldNativeAffineSignedStored432 h e)=V (actualOldNativeAffineSignedStored432 h e):=
    he _ (Finset.mem_image.mpr ⟨e,hm,rfl⟩)
  unfold actualOldNativeAffineSignedField432
  rw [hr]

theorem actualOldNativeAnnularAffineDirectionRestriction432
    (E:Finset (Link n))(w:ActualFrameInput n)(L:(Link n×Fin 3)→ℝ)
    (hL:∀q,q.1∉E→L q=0):
    (∑q:Link n×Fin 3,actualOldNativeMarkReadRestriction432 E w q*L q)=
      ∑q:Link n×Fin 3,w q*L q:=by
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq:q.1∈E
  · simp [actualOldNativeMarkReadRestriction432,hq]
  · simp [actualOldNativeMarkReadRestriction432,hq,hL q hq]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSignedReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularAffineDirectionRestriction432
