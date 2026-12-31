import ActualKernelReindex
import ActualOccupiedPaperRouteCore432

/-! Original raw hard fine site/route reindex, split independently
of the stationary tree/Hessian/ordinary source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
variable {N:ℕ+}
/-- True ordinary site equivalence on physical hard fine stored
links; no extra center when forming tree coordinate A on raw U. -/
theorem actualFirstRawHardSite_step432 (cutHard:Paper.Lattice (N*2))
    (x:Site (N*2).val)(e:Step):
    siteEquiv (N*2) cutHard (stepEnd x e)=
      actualOccupiedPaperEnd (siteEquiv (N*2) cutHard x) e:=by
  rcases e with i|i
  · exact advance_equal (N*2) cutHard x i
  · change siteEquiv (N*2) cutHard (retreat x i)=
      siteEquiv (N*2) cutHard x-Paper.unitStep i
    have h:=advance_equal (N*2) cutHard (retreat x i) i
    rw [advance_retreat] at h
    rw [h]
    abel

theorem actualFirstRawHardSite_route432 (cutHard:Paper.Lattice (N*2))
    (x:Site (N*2).val)(p:List Step):
    siteEquiv (N*2) cutHard (endSigned x p)=
      actualOccupiedPaperRouteEnd (siteEquiv (N*2) cutHard x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons e p ih=>
    simp only [endSigned,actualOccupiedPaperRouteEnd]
    rw [ih,actualFirstRawHardSite_step432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardSite_step432
#print axioms Step17Source.Occupied.Marked.actualFirstRawHardSite_route432
