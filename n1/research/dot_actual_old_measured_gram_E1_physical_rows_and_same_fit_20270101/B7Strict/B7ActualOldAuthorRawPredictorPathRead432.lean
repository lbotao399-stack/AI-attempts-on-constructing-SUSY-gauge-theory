import B7ActualOldAuthorSiteCoordinateCore432
import YM.Lattice.Box
import OriginalActualNativeSignedPathStokes948
import B7ActualOldAuthorPhysicalGroupChord432

/-! Exact target signed path reads in the native original chart,
including reverse stored predecessor. -/
noncomputable section
namespace B7ActualOldAuthorRawPredictor
open YM YM.Lattice
open B7ActualOldAuthorSiteCoordinate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948
open B7ActualOldAuthorPhysicalGroup
variable {f:Side}
local instance : NeZero f.val:=⟨f.ne_zero⟩

def nativeStep (d:YM.Lattice.Step) : XuGap.ActualNativeSignedRootedPredictor851.Step :=
  if d.neg then .inr d.dir else .inl d.dir
def nativeRoute (x y:Cover) (o:Order) : List XuGap.ActualNativeSignedRootedPredictor851.Step :=
  (route x y o).map nativeStep

def nativeGauge (cut:YM.Lattice.Site f) (U:Links (Per f) YM.CF.SU.E) :
    Config f.val :=
  fun e=>groupEquiv.symm (U (siteEquiv f cut e.1,e.2))

theorem nativeRetreatSite (cut:YM.Lattice.Site f) (x:NativeSite f) (i:Fin 4) :
    siteEquiv f cut (retreat x i)=siteEquiv f cut x-step i := by
  have hh:=advance_equal f cut (retreat x i) i
  rw [advance_retreat] at hh
  change siteEquiv f cut x=siteEquiv f cut (retreat x i)+step i at hh
  rw [hh]
  abel

theorem nativeStepSite (cut:YM.Lattice.Site f) (x:NativeSite f) (d:YM.Lattice.Step) :
    siteEquiv f cut (stepEnd x (nativeStep d))=
      siteEquiv f cut x+d.vec := by
  rcases d with ⟨i,b|b⟩
  · exact advance_equal f cut x i
  · simp [nativeStep,stepEnd,YM.Lattice.Step.vec,nativeRetreatSite,sub_eq_add_neg]

theorem nativeStepRead (cut:YM.Lattice.Site f) (U:Links (Per f) YM.CF.SU.E)
    (x:NativeSite f) (d:YM.Lattice.Step) :
    groupEquiv (stepUnit (nativeGauge cut U) x (nativeStep d))=
      d.read U (siteEquiv f cut x) := by
  rcases d with ⟨i,b|b⟩
  · simp [nativeStep,stepUnit,nativeGauge,YM.Lattice.Step.read,YM.Lattice.Step.used]
  · simp [nativeStep,stepUnit,nativeGauge,YM.Lattice.Step.read,YM.Lattice.Step.used,
      nativeRetreatSite]

theorem nativeTravel (cut:YM.Lattice.Site f) (U:Links (Per f) YM.CF.SU.E)
    (x:NativeSite f) (w:Walk) :
    groupEquiv (signedTransport (nativeGauge cut U) x (w.map nativeStep))=
      travel U (siteEquiv f cut x) w := by
  induction w generalizing x with
  | nil=>simp [signedTransport,travel]
  | cons d w ih=>
    simp only [List.map_cons,signedTransport,travel,map_mul]
    rw [nativeStepRead,ih,nativeStepSite]

theorem expandTravel (U:Links (Per f) YM.CF.SU.E)
    (b:YM.Lattice.Site f) (x:Cover) (w:Walk) :
    travel (expandAt b U) x w=travel U (wrap f x+b) w := by
  induction w generalizing x with
  | nil=>rfl
  | cons d w ih=>
    rw [travel,travel,ih,map_add,wrap_vec]
    congr 1
    · rcases d with ⟨i,b'|b'⟩ <;>
        simp [expandAt,YM.Lattice.Step.read,YM.Lattice.Step.used]
      congr 2
      abel
    · congr 1
      abel

theorem nativeExpandedTravel (cut:YM.Lattice.Site f)
    (U:Links (Per f) YM.CF.SU.E) (b:YM.Lattice.Site f) (x:Cover) (w:Walk) :
    groupEquiv (signedTransport (nativeGauge cut U)
      ((siteEquiv f cut).symm (wrap f x+b)) (w.map nativeStep))=
      travel (expandAt b U) x w := by
  rw [nativeTravel,Equiv.apply_symm_apply,expandTravel]

end B7ActualOldAuthorRawPredictor
