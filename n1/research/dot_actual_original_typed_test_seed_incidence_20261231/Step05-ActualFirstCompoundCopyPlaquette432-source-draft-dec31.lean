import Step05ActualFirstCompoundCopy432
import OriginalActualNativeAdditiveAxialCurl851

/-! Exact copied raw plaquette before all physical row estimates.
The first collapse is hard true parity; second is the original
centered replica. No smallness assumption or altered gauge input. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
variable {N M:ℕ+} (L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstHardNativeParent432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (x:Site (N*2).val):Site N.val:=
  (siteEquiv N cutN).symm (hardMidParent N (siteEquiv (N*2) cutF x))

def actualFirstHardNativeCross432 (cutF:Paper.Lattice (N*2))
    (x:Site (N*2).val)(j:Fin 4):Prop:=
  actualFirstHardCrosses432 N (siteEquiv (N*2) cutF x) j

instance (cutF:Paper.Lattice (N*2))(x:Site (N*2).val)(j:Fin 4):
    Decidable (actualFirstHardNativeCross432 cutF x j):=by
  unfold actualFirstHardNativeCross432
  infer_instance

theorem actualFirstHardNativeParentStep432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (x:Site (N*2).val)(j:Fin 4):
    actualFirstHardNativeParent432 cutF cutN (advance x j)=
      if actualFirstHardNativeCross432 cutF x j then
        advance (actualFirstHardNativeParent432 cutF cutN x) j
      else actualFirstHardNativeParent432 cutF cutN x:=by
  classical
  apply (siteEquiv N cutN).injective
  unfold actualFirstHardNativeParent432 actualFirstHardNativeCross432
  rw [advance_equal,Equiv.apply_symm_apply,actualFirstHardMidParentStep432]
  split_ifs <;> simp [advance_equal]

theorem actualFirstHardNativeCrossOther432
    (cutF:Paper.Lattice (N*2))(x:Site (N*2).val)(j i:Fin 4)(hji:j≠i):
    actualFirstHardNativeCross432 cutF (advance x j) i↔
      actualFirstHardNativeCross432 cutF x i:=by
  unfold actualFirstHardNativeCross432 actualFirstHardCrosses432
  rw [advance_equal]
  simp [Paper.unitStep,Pi.add_apply,Pi.single_eq_of_ne hji]

theorem actualFirstHardNativeCopy_read432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (V:Config N.val)(e:Link (N*2).val):
    actualFirstHardNativeCopy432 cutF cutN V e=
      if actualFirstHardNativeCross432 cutF e.1 e.2 then
        V (actualFirstHardNativeParent432 cutF cutN e.1,e.2) else 1:=rfl

theorem actualFirstHardNativeCopyPlaquette432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (V:Config N.val)(x:Site (N*2).val)(j i:Fin 4)(hji:j≠i):
    plaquetteGroup (actualFirstHardNativeCopy432 cutF cutN V) x j i=
      if actualFirstHardNativeCross432 cutF x j ∧ actualFirstHardNativeCross432 cutF x i then
        plaquetteGroup V (actualFirstHardNativeParent432 cutF cutN x) j i else 1:=by
  classical
  unfold plaquetteGroup
  simp only [actualFirstHardNativeCopy_read432,
    actualFirstHardNativeCrossOther432 cutF x j i hji,
    actualFirstHardNativeCrossOther432 cutF x i j hji.symm,
    actualFirstHardNativeParentStep432 cutF cutN x j,
    actualFirstHardNativeParentStep432 cutF cutN x i]
  by_cases hj:actualFirstHardNativeCross432 cutF x j <;>
    by_cases hi:actualFirstHardNativeCross432 cutF x i <;> simp [hj,hi]

/-- Exact raw copied plaquette equals coarse plaquette only at the
genuine two hard AND two soft crossings. Otherwise identity. -/
theorem actualFirstCompoundCopyPlaquette432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(hNM:N.val=L*M.val)
    (W:Config M.val)(x:Site (N*2).val)(j i:Fin 4)(hji:j≠i):
    plaquetteGroup (actualFirstCompoundNativeCopy432 L cutF cutN W) x j i=
    if (actualFirstHardNativeCross432 cutF x j ∧ actualFirstHardNativeCross432 cutF x i) ∧
      (crosses L (actualFirstHardNativeParent432 cutF cutN x) j ∧
       crosses L (actualFirstHardNativeParent432 cutF cutN x) i) then
      plaquetteGroup W (physicalParent L (actualFirstHardNativeParent432 cutF cutN x)) j i
    else 1:=by
  classical
  unfold actualFirstCompoundNativeCopy432
  rw [actualFirstHardNativeCopyPlaquette432 cutF cutN _ x j i hji]
  rw [centeredReplicaPlaquette L hNM W _ j i hji]
  split_ifs <;> simp_all

/-- Physical coarse native vertex label underlying both copy branches. -/
def actualFirstCompoundNativeParent432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (x:Site (N*2).val):Site M.val:=
  physicalParent L (actualFirstHardNativeParent432 cutF cutN x)

/-- Pullback of actual gradient in the common physical raw chart.
No identification of different independently selected tree slices. -/
theorem actualFirstCompoundCopyGradient432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(hNM:N.val=L*M.val)
    (φ:Site M.val→Fin 3→ℝ)(e:Link (N*2).val)(c:Fin 3):
    actualFirstCompoundCopyLinear432 L cutF cutN
      (fun k a=>φ (advance k.1 k.2) a-φ k.1 a) e c=
      φ (actualFirstCompoundNativeParent432 (M:=M) L cutF cutN (advance e.1 e.2)) c-
      φ (actualFirstCompoundNativeParent432 (M:=M) L cutF cutN e.1) c:=by
  classical
  unfold actualFirstCompoundCopyLinear432 actualFirstCompoundNativeParent432
    actualFirstCompoundCrosses432
  rw [actualFirstHardNativeParentStep432]
  unfold actualFirstHardNativeCross432
  by_cases hh:actualFirstHardCrosses432 N (siteEquiv (N*2) cutF e.1) e.2
  · simp only [hh,if_true,true_and]
    rw [physicalParentAdvance L hNM]
    unfold actualFirstHardNativeParent432 physicalParent compoundNativeParent
    split_ifs <;> simp_all
  · simp [hh]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCompoundCopyPlaquette432
