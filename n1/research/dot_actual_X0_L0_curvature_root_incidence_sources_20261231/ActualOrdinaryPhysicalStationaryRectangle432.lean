import ActualOrdinaryPhysicalQboxMesh432

/-! Literal allowed original physical stationary patch rectangle,
side n=(2J+6)L−1, with true all-point lattice index, root and
actual ordered offset membership. This is a chosen original
admitted stationary patch, not a substitute for sampled charts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N M:ℕ+}

def actualOrdinaryStationaryPatchRadius432 (step:ActualOrdinaryHistoryStep):ℕ:=
  (step.J+3)*step.L-1

abbrev ActualOrdinaryStationaryRectangle432 (step:ActualOrdinaryHistoryStep):Type:=
  Fin 4→Fin (2*actualOrdinaryStationaryPatchRadius432 step+1)

def actualOrdinaryStationaryRectangleLift432 (step:ActualOrdinaryHistoryStep)
    (x:ActualOrdinaryStationaryRectangle432 step):LiftVector:=
  fun i=>((x i).val:ℤ)-(actualOrdinaryStationaryPatchRadius432 step:ℤ)

def actualOrdinaryStationaryRectangleRoot432 (step:ActualOrdinaryHistoryStep):
    ActualOrdinaryStationaryRectangle432 step:=
  fun _=>⟨actualOrdinaryStationaryPatchRadius432 step,by omega⟩

theorem actualOrdinaryStationaryRectangleRootLift432 (step:ActualOrdinaryHistoryStep):
    actualOrdinaryStationaryRectangleLift432 step (actualOrdinaryStationaryRectangleRoot432 step)=0:=by
  funext i; simp [actualOrdinaryStationaryRectangleLift432,actualOrdinaryStationaryRectangleRoot432]

theorem actualOrdinaryStationaryRectangleLiftBounds432 (step:ActualOrdinaryHistoryStep)
    (x:ActualOrdinaryStationaryRectangle432 step)(i:Fin 4):
    |actualOrdinaryStationaryRectangleLift432 step x i|≤(actualOrdinaryStationaryPatchRadius432 step:ℤ):=by
  have h:=(x i).isLt
  unfold actualOrdinaryStationaryRectangleLift432
  omega

theorem actualOrdinaryStationaryRectangleLiftInjective432 (step:ActualOrdinaryHistoryStep):
    Function.Injective (actualOrdinaryStationaryRectangleLift432 step):=by
  intro x y h
  funext i; apply Fin.ext
  have he:=congrFun h i
  unfold actualOrdinaryStationaryRectangleLift432 at he
  omega

def actualOrdinaryStationaryRectangleMember432 (step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(hz:∀i,|z i|≤(actualOrdinaryStationaryPatchRadius432 step:ℤ)):
    ActualOrdinaryStationaryRectangle432 step:=
  fun i=>⟨(z i+(actualOrdinaryStationaryPatchRadius432 step:ℤ)).toNat,by
    have h:=abs_le.mp (hz i)
    omega⟩

theorem actualOrdinaryStationaryRectangleMemberLift432 (step:ActualOrdinaryHistoryStep)
    (z:LiftVector)(hz:∀i,|z i|≤(actualOrdinaryStationaryPatchRadius432 step:ℤ)):
    actualOrdinaryStationaryRectangleLift432 step
      (actualOrdinaryStationaryRectangleMember432 step z hz)=z:=by
  funext i
  unfold actualOrdinaryStationaryRectangleLift432 actualOrdinaryStationaryRectangleMember432
  have h:=abs_le.mp (hz i)
  omega

theorem actualOrdinaryStationarySampleOffsetBound432 (step:ActualOrdinaryHistoryStep)
    (d:ActualFirstVariableOffsetChoice step.L step.J)(i:Fin 4):
    |actualFirstVariableOffset step.L step.J d i|≤(actualOrdinaryStationaryPatchRadius432 step:ℤ):=by
  have hL:0<step.L:=step.hL
  have hslot(j:Fin step.J):
      |((d j i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ):=by
    have hj:=(d j i).isLt
    omega
  unfold actualFirstVariableOffset
  calc
    _≤∑j:Fin step.J,|((d j i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|:=abs_sum_le_sum_abs _ _
    _≤∑j:Fin step.J,(step.L:ℤ):=Finset.sum_le_sum (fun j _=>hslot j)
    _=(step.J:ℤ)*(step.L:ℤ):=by simp [nsmul_eq_mul]
    _≤_:=by
      unfold actualOrdinaryStationaryPatchRadius432
      have h:(0:ℤ)<step.L:=by exact_mod_cast hL
      push_cast [Nat.cast_sub (by positivity:1≤(step.J+3)*step.L)]
      nlinarith

theorem actualOrdinaryStationaryRectangleSamples432 (step:ActualOrdinaryHistoryStep):
    ∀d:ActualFirstVariableOffsetChoice step.L step.J,
      ∃x:ActualOrdinaryStationaryRectangle432 step,
        actualOrdinaryStationaryRectangleLift432 step x=actualFirstVariableOffset step.L step.J d:=by
  intro d
  exact ⟨actualOrdinaryStationaryRectangleMember432 step (actualFirstVariableOffset step.L step.J d)
    (actualOrdinaryStationarySampleOffsetBound432 step d),
    actualOrdinaryStationaryRectangleMemberLift432 step _ _⟩

theorem actualOrdinaryCentralOffsetRectangleBound432 (step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N)(i:Fin 4):
    |actualOrdinaryStationaryOffset step.L x i|≤(actualOrdinaryStationaryPatchRadius432 step:ℤ):=by
  have hL:0<step.L:=step.hL
  have hm:=Nat.mod_lt (x i).val hL
  unfold actualOrdinaryStationaryOffset actualOrdinaryStationaryPatchRadius432
  have h:step.L≤(step.J+3)*step.L-1:=by
    have hp:step.L≤3*step.L:=by omega
    nlinarith
  have h':|((x i).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ):=by omega
  exact h'.trans (by exact_mod_cast h)

def actualOrdinaryStationaryRectangleCentralMember432 (step:ActualOrdinaryHistoryStep)
    (x:Paper.Lattice N):ActualOrdinaryStationaryRectangle432 step:=
  actualOrdinaryStationaryRectangleMember432 step (actualOrdinaryStationaryOffset step.L x)
    (actualOrdinaryCentralOffsetRectangleBound432 step x)

def actualOrdinaryStationaryRectangleData432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)
    (σ:Paper.Lattice M→FrameOrder):
    ActualOrdinaryStationaryPredictorData N M step.L step.J (ActualOrdinaryStationaryRectangle432 step):=
  actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC
    (actualOrdinaryStationaryRectangleLift432 step) (actualOrdinaryStationaryRectangleRoot432 step)
    σ (actualOrdinaryStationaryRectangleSamples432 step)

def actualOrdinaryStationaryRectangleRead432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(cutC:Paper.Lattice M)(cutF:Paper.Lattice N)
    (σ:Paper.Lattice M→FrameOrder):
    ActualOrdinaryJointPatchRead432 step (actualOrdinaryStationaryRectangleData432 step hNM cutC σ) cutF where
  member:=actualOrdinaryStationaryRectangleCentralMember432 step
  hmember x:=by
    unfold actualOrdinaryStationaryRectangleData432 actualOrdinaryStationaryRectangleCentralMember432
    dsimp [actualOrdinaryPredictorDataFromPatches,actualOrderedFrameTable]
    rw [actualStationaryNativeCenter_route,actualPhysicalCanonicalEndCover432,
      actualOrdinaryNativeRootCentered432,actualOrdinaryStationaryRectangleMemberLift432]
    funext i
    have hcoord:=actualA0PhysicalCenteredCoord432 step hNM x i
    have h:actualOrdinaryJointParent432 (M:=M) step x=actualOrdinaryScalarParent (M:=M) step.L x:=rfl
    rw [h]
    unfold actualPhysicalCoverPoint432 actualSmoothRoot
    have he:=congrArg (fun t:ℤ=>(t:ZMod N.val)) hcoord
    push_cast at he ⊢
    rw [ZMod.natCast_zmod_val] at he
    linear_combination -he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryStationaryRectangleRead432
