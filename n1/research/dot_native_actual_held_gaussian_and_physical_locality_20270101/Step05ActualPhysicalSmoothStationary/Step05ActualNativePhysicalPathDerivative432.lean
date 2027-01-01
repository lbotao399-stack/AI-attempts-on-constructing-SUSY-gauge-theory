import Step05ActualNativePhysicalFactorDerivative432

/-! True ordered physical path represented by its original stored
link descriptor and orientation. Positive starts use x; negative
starts use the predecessor, and inverse transport reverses the
same occurrence list and toggles its group orientation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n
local notation "Desc" => RawTopNativePhysicalDescriptor432 n

def rawTopNativeStepDescriptor432(x:Site n)(s:Step):Desc:=
  match s with
  | .inl j=>((x,j),true)
  | .inr j=>((retreat x j,j),false)

def rawTopNativePathDescriptors432(x:Site n):List Step→List Desc
  | []=>[]
  | s::p=>rawTopNativeStepDescriptor432 x s::rawTopNativePathDescriptors432 (stepEnd x s) p

def rawTopNativeDescriptorGroup432(d:Desc)(A:V):SU2:=
  if d.2 then rawTopPhysicalRealFrame432 A 1 d.1 else (rawTopPhysicalRealFrame432 A 1 d.1)⁻¹

def rawTopNativeDescriptorProduct432(ds:List Desc)(A:V):SU2:=
  (ds.map (fun d=>rawTopNativeDescriptorGroup432 d A)).prod

theorem rawTopNativePathDescriptorLength432(x:Site n)(p:List Step):
    (rawTopNativePathDescriptors432 x p).length=p.length:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp [rawTopNativePathDescriptors432,ih]

theorem rawTopNativePathDescriptorProduct432(x:Site n)(p:List Step)(A:V):
    rawTopNativeDescriptorProduct432 (rawTopNativePathDescriptors432 x p) A=
      signedTransport (rawTopPhysicalRealFrame432 A 1) x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    change rawTopNativeDescriptorGroup432 (rawTopNativeStepDescriptor432 x s) A*
      rawTopNativeDescriptorProduct432 (rawTopNativePathDescriptors432 (stepEnd x s) p) A=_
    rw [ih]
    cases s <;> rfl

theorem rawTopNativeDescriptorProductAppend432(ds dt:List Desc)(A:V):
    rawTopNativeDescriptorProduct432 (ds++dt) A=
      rawTopNativeDescriptorProduct432 ds A*rawTopNativeDescriptorProduct432 dt A:=by
  simp [rawTopNativeDescriptorProduct432,List.prod_append]

def rawTopNativeReverseDescriptors432(ds:List Desc):List Desc:=
  ds.reverse.map (fun d=>(d.1,!d.2))

theorem rawTopNativeReverseDescriptorLength432(ds:List Desc):
    (rawTopNativeReverseDescriptors432 ds).length=ds.length:=by
  simp [rawTopNativeReverseDescriptors432]

theorem rawTopNativeDescriptorGroupInv432(d:Desc)(A:V):
    rawTopNativeDescriptorGroup432 (d.1,!d.2) A=(rawTopNativeDescriptorGroup432 d A)⁻¹:=by
  cases d with
  | mk e s=>cases s <;> simp [rawTopNativeDescriptorGroup432]

theorem rawTopNativeReverseDescriptorProduct432(ds:List Desc)(A:V):
    rawTopNativeDescriptorProduct432 (rawTopNativeReverseDescriptors432 ds) A=
      (rawTopNativeDescriptorProduct432 ds A)⁻¹:=by
  induction ds with
  | nil=>simp [rawTopNativeReverseDescriptors432,rawTopNativeDescriptorProduct432]
  | cons d ds ih=>
    rw [show rawTopNativeReverseDescriptors432 (d::ds)=
      rawTopNativeReverseDescriptors432 ds++[(d.1,!d.2)] by simp [rawTopNativeReverseDescriptors432],
      rawTopNativeDescriptorProductAppend432,ih]
    simp [rawTopNativeDescriptorProduct432,rawTopNativeDescriptorGroupInv432]

theorem rawTopNativeDescriptorProductMatrix432(ds:List Desc)(A:V):
    fundamental (rawTopNativeDescriptorProduct432 ds A)=
      rawTopNativeOrderedFunctionProduct432 (ds.map rawTopNativePhysicalDescriptorFactor432) A:=by
  induction ds with
  | nil=>exact fund_one
  | cons d ds ih=>
    change fundamental (rawTopNativeDescriptorGroup432 d A*rawTopNativeDescriptorProduct432 ds A)=
      rawTopNativePhysicalDescriptorFactor432 d A*
        rawTopNativeOrderedFunctionProduct432 (ds.map rawTopNativePhysicalDescriptorFactor432) A
    rw [fund_mul,ih]
    congr 1
    unfold rawTopNativeDescriptorGroup432 rawTopNativePhysicalDescriptorFactor432
    by_cases h:d.2 <;> simp [h]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePathDescriptorProduct432
#print axioms Step17Source.Occupied.Marked.rawTopNativeReverseDescriptorProduct432
#print axioms Step17Source.Occupied.Marked.rawTopNativeDescriptorProductMatrix432
