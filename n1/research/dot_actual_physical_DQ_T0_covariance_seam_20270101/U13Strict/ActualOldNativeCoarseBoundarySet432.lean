import ActualOldNativeCoarseBoundaryComparison432
import ActualOldNativeCenteredForestCoordinateCore432

/-! Exact actual positive stored coarse boundary, four distinct links
for period >1. Native index equality and physical axis order,
not an assumed cardinality. Original Eq10.5 finite roster form. -/
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
variable {m:ℕ}[NeZero m]

def actualOldNativeCoarseBoundarySet432(f:RegisteredFace m):Finset (RegisteredBond m):=by
  classical exact Finset.univ.image (actualOldNativeCoarseBoundaryRead432 f)

theorem actualOldNativePositiveFaceAxes432(a:HistTwo):orderedFaceAxis a 0<orderedFaceAxis a 1:=by
  unfold orderedFaceAxis
  simp only [if_pos rfl,show (1:Fin 2)≠0 by decide,if_neg]
  exact Finset.min'_lt_max'_of_card a.val (by rw [a.property];omega)

theorem actualOldNativeCoarseAdvanceNe432 (hm:1<m)(x:Site m)(i:Fin 4):advance x i≠x:=by
  intro he
  have hh:=actualOldNativeCoordAdvance432 x i i
  rw [he,if_pos rfl] at hh
  have hz:(1:ZMod m)=0:=add_left_cancel (hh.symm.trans (add_zero _).symm)
  have hv:=congrArg ZMod.val hz
  rw [ZMod.val_one'' (by omega : m≠1),ZMod.val_zero] at hv
  omega

theorem actualOldNativeCoarseBoundaryReadInjective432(hm:1<m)(f:RegisteredFace m):
    Function.Injective (actualOldNativeCoarseBoundaryRead432 f):=by
  have ha:orderedFaceAxis f.2 0≠orderedFaceAxis f.2 1:=ne_of_lt (actualOldNativePositiveFaceAxes432 f.2)
  have h0:=actualOldNativeCoarseAdvanceNe432 hm f.1 (orderedFaceAxis f.2 0)
  have h1:=actualOldNativeCoarseAdvanceNe432 hm f.1 (orderedFaceAxis f.2 1)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [actualOldNativeCoarseBoundaryRead432,Prod.mk.injEq,ha,Ne.symm ha,h0,Ne.symm h0,h1,Ne.symm h1] at hij ⊢

theorem actualOldNativeCoarseBoundarySetSum432(hm:1<m)(f:RegisteredFace m)(g:RegisteredBond m→ℝ):
    (∑i:Fin 4,g (actualOldNativeCoarseBoundaryRead432 f i))=∑b∈actualOldNativeCoarseBoundarySet432 f,g b:=by
  classical
  unfold actualOldNativeCoarseBoundarySet432
  rw [Finset.sum_image]
  exact fun _ _ _ _ h=>actualOldNativeCoarseBoundaryReadInjective432 hm f h

theorem actualOldNativeCoarseBoundarySetCard432(hm:1<m)(f:RegisteredFace m):
    (actualOldNativeCoarseBoundarySet432 f).card=4:=by
  classical
  unfold actualOldNativeCoarseBoundarySet432
  rw [Finset.card_image_of_injective _ (actualOldNativeCoarseBoundaryReadInjective432 hm f)]
  simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoundarySetSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCoarseBoundarySetCard432
