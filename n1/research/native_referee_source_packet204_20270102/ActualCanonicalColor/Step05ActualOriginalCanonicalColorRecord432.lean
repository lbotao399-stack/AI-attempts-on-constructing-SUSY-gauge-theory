import Step05ActualOriginalTagAxisDecomposition432
import Step05ActualOriginalColorInverseTag432

/-! Exact canonical finite site-color code for the original one
physical ξ instruction draw. Central mark normalization implements
the original simultaneous signed-axis/charge orbit quotient. No
new random proper site color. Source draft; long dependent transport
proofs need replay. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (R:ℕ):DecidableEq (RecordBall R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

def actualTagForwardBall432 (f:PhysicalSignedTagGroup)(R:ℕ)(v:RecordBall R):
    RecordBall R:=
  (signedBallEquiv (actualTagAxisPerm432 f) (actualTagAxisSign432 f) R).symm v

def actualTagForwardDisplacement432 (f:PhysicalSignedTagGroup)(R:ℕ)
    (v:RecordDisplacement R):RecordDisplacement R:=
  ⟨actualTagForwardBall432 f R v.val,by
    intro h
    have he:=actualTagPullbackForward432 f v.val.val
    change signedAxis (actualTagAxisPerm432 f) (actualTagAxisSign432 f)
       ((actualTagForwardBall432 f R v.val).val)=v.val.val at he
    rw [h,map_zero] at he
    exact v.property he.symm⟩

def actualTagPullbackBall432 (f:PhysicalSignedTagGroup)(R:ℕ)(v:RecordBall R):
    RecordBall R:=
  signedBallEquiv (actualTagAxisPerm432 f) (actualTagAxisSign432 f) R v

def actualTagPullbackDisplacement432 (f:PhysicalSignedTagGroup)(R:ℕ)
    (v:RecordDisplacement R):RecordDisplacement R:=
  signedDisplacementRead (actualTagAxisPerm432 f) (actualTagAxisSign432 f) R v

theorem actualTagForwardPullbackBall432 (f:PhysicalSignedTagGroup)(R:ℕ)(v:RecordBall R):
    actualTagForwardBall432 f R (actualTagPullbackBall432 f R v)=v:=by
  exact Equiv.symm_apply_apply _ _

theorem actualTagForwardPullbackDisplacement432 (f:PhysicalSignedTagGroup)(R:ℕ)(v:RecordDisplacement R):
    actualTagForwardDisplacement432 f R (actualTagPullbackDisplacement432 f R v)=v:=by
  apply Subtype.ext
  exact actualTagForwardPullbackBall432 f R v.val

theorem actualTagForwardBetweenBall432 (fx fy:PhysicalSignedTagGroup)(R:ℕ)(v:RecordBall R):
    actualTagForwardBall432 fy R (actualTagPullbackBall432 fx R v)=
      actualTagPullbackBall432 (fx*fy⁻¹) R v:=by
  apply Subtype.ext
  exact actualTagForward_between432 fx fy v.val

theorem actualTagForwardBetweenDisplacement432 (fx fy:PhysicalSignedTagGroup)(R:ℕ)
    (v:RecordDisplacement R):
    actualTagForwardDisplacement432 fy R (actualTagPullbackDisplacement432 fx R v)=
      actualTagPullbackDisplacement432 (fx*fy⁻¹) R v:=by
  apply Subtype.ext
  exact actualTagForwardBetweenBall432 fx fy R v.val

abbrev ActualNormalizedInstructionRecord432 (r:ℕ):=
  (RecordDisplacement (384*r) → RecordBall (384*r) → Fin 4)×
    (RecordBall (147456*r) → PhysicalSignedTagGroup)

noncomputable def actualNormalizedInstructionRecordFintype432 (r:ℕ): Fintype (ActualNormalizedInstructionRecord432 r) := by
  classical
  exact Fintype.ofFinite _
attribute [instance 10000] actualNormalizedInstructionRecordFintype432

def actualInstructionCentralMark432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x:Index):PhysicalSignedTagGroup:=
  finiteAuxRead 384 (147456*r) (actualAuxLift a.2) x
    ⟨0,by intro j;simp⟩

def actualNormalizedInstructionRecord432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x:Index):ActualNormalizedInstructionRecord432 r:=
  let f:=actualInstructionCentralMark432 r a x
  (fun v z=>finiteColorRead (384*r) (actualColorLift (384*r) a.1) x
      (actualTagForwardDisplacement432 f (384*r) v) (actualTagForwardBall432 f (384*r) z),
    fun w=>f⁻¹*finiteAuxRead 384 (147456*r) (actualAuxLift a.2) x
      (actualTagForwardBall432 f (147456*r) w))

/-- A fixed numbering of the finite canonical records, independent
of period. This implements numbering the orbit representatives,
not arbitrary fresh site-color priorities. -/
def actualOriginalInstructionColorEquiv432(r:ℕ):ActualNormalizedInstructionRecord432 r ≃ Fin (Fintype.card (ActualNormalizedInstructionRecord432 r)) := Fintype.equivFin _

def actualOriginalInstructionColor432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x:Index):Fin (Fintype.card (ActualNormalizedInstructionRecord432 r)):=
  actualOriginalInstructionColorEquiv432 r (actualNormalizedInstructionRecord432 r a x)

theorem actualOriginalColorEqRecord432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x y:Index)(h:actualOriginalInstructionColor432 r a x=
      actualOriginalInstructionColor432 r a y):
    actualNormalizedInstructionRecord432 r a x=actualNormalizedInstructionRecord432 r a y:=
  (actualOriginalInstructionColorEquiv432 r).injective h

/-- Equal actual normalized records reconstruct the original displayed
signed record equality with the inverse physical tag, not an
independent coincidence of color arrays. -/
theorem actualOriginalColorEqPhysical432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (x y:Index)(h:actualOriginalInstructionColor432 r a x=
      actualOriginalInstructionColor432 r a y):
    let g:=actualInstructionCentralMark432 r a x*
      (actualInstructionCentralMark432 r a y)⁻¹
    physicalColorRecordsAgree (actualTagAxisPerm432 g) (actualTagAxisSign432 g) r
      (actualColorLift (384*r) a.1) x y ∧
    physicalAuxRecordsAgree (actualTagAxisPerm432 g) (actualTagAxisSign432 g) g⁻¹ r
      (actualAuxLift a.2) x y:=by
  let fx:=actualInstructionCentralMark432 r a x
  let fy:=actualInstructionCentralMark432 r a y
  let g:=fx*fy⁻¹
  change physicalColorRecordsAgree (actualTagAxisPerm432 g) (actualTagAxisSign432 g) r
      (actualColorLift (384*r) a.1) x y ∧
    physicalAuxRecordsAgree (actualTagAxisPerm432 g) (actualTagAxisSign432 g) g⁻¹ r
      (actualAuxLift a.2) x y
  have hr:=actualOriginalColorEqRecord432 r a x y h
  constructor
  · intro v z
    have hc:=congrFun (congrFun (congrArg Prod.fst hr)
        (actualTagPullbackDisplacement432 fx (384*r) v))
        (actualTagPullbackBall432 fx (384*r) z)
    change finiteColorRead (384*r) (actualColorLift (384*r) a.1) x
      (actualTagForwardDisplacement432 fx _ (actualTagPullbackDisplacement432 fx _ v))
      (actualTagForwardBall432 fx _ (actualTagPullbackBall432 fx _ z))=
      finiteColorRead (384*r) (actualColorLift (384*r) a.1) y
      (actualTagForwardDisplacement432 fy _ (actualTagPullbackDisplacement432 fx _ v))
      (actualTagForwardBall432 fy _ (actualTagPullbackBall432 fx _ z)) at hc
    rw [actualTagForwardPullbackDisplacement432,actualTagForwardPullbackBall432,
      actualTagForwardBetweenDisplacement432,actualTagForwardBetweenBall432] at hc
    exact hc
  · intro w
    have ha:=congrFun (congrArg Prod.snd hr)
      (actualTagPullbackBall432 fx (147456*r) w)
    change fx⁻¹*finiteAuxRead _ _ _ x
      (actualTagForwardBall432 fx _ (actualTagPullbackBall432 fx _ w))=
      fy⁻¹*finiteAuxRead _ _ _ y
      (actualTagForwardBall432 fy _ (actualTagPullbackBall432 fx _ w)) at ha
    rw [actualTagForwardPullbackBall432,actualTagForwardBetweenBall432] at ha
    change finiteAuxRead 384 (147456*r) (actualAuxLift a.2) y
      (actualTagPullbackBall432 g (147456*r) w)=
      g⁻¹*finiteAuxRead 384 (147456*r) (actualAuxLift a.2) x w
    let X:=finiteAuxRead 384 (147456*r) (actualAuxLift a.2) x w
    let Y:=finiteAuxRead 384 (147456*r) (actualAuxLift a.2) y (actualTagPullbackBall432 g (147456*r) w)
    have he:fx⁻¹*X=fy⁻¹*Y:=ha
    change Y=g⁻¹*X
    calc
      Y=fy*(fy⁻¹*Y):=by group
      _=fy*(fx⁻¹*X):=congrArg (fun u:PhysicalSignedTagGroup=>fy*u) he.symm
      _=g⁻¹*X:=by dsimp [g];group

theorem actualOriginalProperColor432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*r) a)(x y:Index)
    (hnear:∀j,|y j-x j|≤(r:ℤ))(hne:y≠x):
    actualOriginalInstructionColor432 r a x≠actualOriginalInstructionColor432 r a y:=by
  intro h
  let g:=actualInstructionCentralMark432 r a x*
      (actualInstructionCentralMark432 r a y)⁻¹
  let p:=actualTagAxisPerm432 g
  let e:=actualTagAxisSign432 g
  let t:=y-signedAxis p e x
  have ht:signedAxis p e x+t=y:=by dsimp [t];abel
  have htag:actualSignedTag p e g.2=g:=actualTagDecompose432 g
  have hn:=actualGeneratedNearbyRecordDistinctInverseTag432 r a ha p e g.2 t x
    (by rw [ht]; exact hnear) (by rw [ht]; exact hne)
  rw [ht,htag] at hn
  exact hn (actualOriginalColorEqPhysical432 r a x y h)

#print axioms actualOriginalProperColor432
end
end XuGap.ActualRepairInstructionOrbit851
