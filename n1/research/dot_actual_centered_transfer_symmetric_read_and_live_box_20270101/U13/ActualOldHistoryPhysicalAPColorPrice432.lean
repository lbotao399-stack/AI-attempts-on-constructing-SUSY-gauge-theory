import ActualOldHistoryBandCompleteRowPrice432
import ActualOldHistoryBandCompleteColumnPrice432

/-! Literal AP and color-entry receipts for the actual old
history bank. Source-only: no numerical oracle for AP or
physical adjoint compactness is needed. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}

theorem actualOldHistoryPaperAPNorm432(cut x:Paper.Lattice N)(p:List Step):
    ‖actualOccupiedPaperAP cut x p‖=1:=by
  induction p generalizing x with
  | nil=>simp [actualOccupiedPaperAP]
  | cons s q ih=>
    simp only [actualOccupiedPaperAP,norm_mul,ih,mul_one]
    split <;> simp

theorem actualOldHistoryPaperAdjointEntryNorm432(g:Paper.SU2)(c d:Fin 3):
    ‖Paper.adjoint g c d‖≤1:=
  entry_norm_bound_of_unitary (Paper.adjoint_unitary g) c d

theorem actualOldHistoryPaperTransportEntryNorm432(U:Paper.GaugeField N)
    (x:Paper.Lattice N)(route:List Step)(c d:Fin 3):
    ‖Paper.adjoint (actualOccupiedPaperTransport U x route) c d‖≤1:=
  actualOldHistoryPaperAdjointEntryNorm432 _ _ _

end
end Step17Source.Occupied.Marked
