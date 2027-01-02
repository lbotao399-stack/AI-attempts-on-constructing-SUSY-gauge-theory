import ActualExplicitStationaryPhysicalReadJan02
import ActualCorrectedRegionalClosedScalarJan02
import ActualOldStationaryScalarPairPhysicalRead432
import ActualOldStationaryScalarAveragedRJRead432

/-! Explicit centered ROOT and PARENT rebind of selected closed scalar exponent bank for the newly fitted
same-law reference. Every actual root label is retained; old unit
metric reads are original; regional comparisons retain both endpoint
records before original owner selection. Source-only, strict native dependency replay pending. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.OriginalCorrectedRegionalClosedScalarJan02
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M : ℕ+} {Read : Type}

/-- Actual centered root, using the literal native contour author
anchor convention in `actualCompressionScalarAuthorAnchor`.
No use of the unavailable historical stationary scalar slot helper. -/
def scalarRootSlot (cut u : Paper.Lattice N) : Slot N :=
  slotEquiv N (u+actualCenteredCoarseShift N cut,0,0)

/-- The direct anchor is injective on actual centered scalar roots. -/
theorem scalarRootSlot_injective (cut : Paper.Lattice N) :
    Function.Injective (scalarRootSlot cut) := by
  intro u v huv
  have h := (slotEquiv N).injective huv
  have hsite : u+actualCenteredCoarseShift N cut =
      v+actualCenteredCoarseShift N cut := congrArg Prod.fst h
  exact add_right_cancel hsite

/-- Same root formula as the literal native positive contour diagonal. -/
theorem scalarRootSlot_compressionAnchor (L:ℕ) (cut:Paper.Lattice M)
    (i:SpinCompression N M) :
    scalarRootSlot cut (actualCompressionRootParent L i)=
      actualCompressionScalarAuthorAnchor L cut i := rfl

abbrev ScalarRootKey (N : ℕ+) :=
  Σ x : Paper.Lattice N,AveragedScalarKey x

abbrev UnitRootKey (N : ℕ+) := ActualFirstStationaryUnitRootKey N

variable (B : ActualStationaryScalarTensor N)
variable (U : Paper.GaugeField N) (r : ActualStationaryLink N→List Read)
variable (keepR : Finset (ScalarRootKey N)) (keepJ : Finset (UnitRootKey N))
variable (cut : Paper.Lattice N) (stride : ℕ) (a : ℝ)

def explicitRBank : PathMatrix (Slot N) (Slot N) where
  Path i j := {p : keepR // i=scalarRootSlot cut p.val.1 ∧ j=i}
  finite i j := by classical infer_instance
  coef i j p := averagedScalarPairValue B U p.val.val.1 p.val.val.2
  weight i j p :=
    Real.exp (a*stride*(∑ q : Fin 2,
      (scalarOccurrence p.val.val.2.2.2 q).route.length))
  weight_nonneg _ _ _ := (Real.exp_pos _).le

def explicitRReads (i j : Slot N)
    (p : (explicitRBank B U keepR cut stride a).Path i j) : List Read :=
  averagedScalarPairReads r p.val.val.1 p.val.val.2

variable (gaugeHs : List ActualOrdinaryHistoryStep) (σ : ℝ)

/-- Literal original complete old unit coefficient/key/read with the
SAME explicit centered root as R and the positive contour scalar.
Only the unavailable historical scalar anchor is replaced. -/
def explicitJBank : PathMatrix (Slot N) (Slot N) where
  Path i j := {p:ActualStationaryUnitHKey keepJ //
    i=j ∧ scalarRootSlot cut (actualStationaryUnitHRoot keepJ p)=i}
  finite i j := by classical infer_instance
  coef _ _ p :=
    let k:=p.val
    (1/((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ))) *
      actualOldStationaryHistoryUnitPairValue432 gaugeHs σ
        (actualStationaryHPullField k.2.1 k.1 U) k.2.2.val.1 k.2.2.val.2
  weight _ _ p:=Real.exp (a*stride*(actualOldScalarJHCompleteRead432 (fun e=>[e]) keepJ p.val).length)
  weight_nonneg _ _ _:=le_of_lt (Real.exp_pos _)

def explicitJReads (i j : Slot N)
    (p : (explicitJBank U keepJ cut stride a gaugeHs σ).Path i j) : List Read :=
  actualStationaryUnitHRead keepJ r p.val++actualOldScalarJHCompleteRead432 r keepJ p.val

def explicitIBank : PathMatrix (Slot N) (Slot N) :=
  addPath (explicitRBank B U keepR cut stride a)
    (scalePath (-(candidateUf B:ℂ)) (explicitJBank U keepJ cut stride a gaugeHs σ))

def explicitIReads (i j : Slot N)
    (p : (explicitIBank B U keepR keepJ cut stride a gaugeHs σ).Path i j) :
    List Read :=
  match p with
  | .inl x => explicitRReads B U r keepR cut stride a i j x
  | .inr y => explicitJReads U r keepJ cut stride a gaugeHs σ i j y

/-- Exact old-own centered root u enters the same parent as the
actual `explicitIncomingScalarRoot` measurement. The fine field is
read at u+c (not at a different field), c=(L−1)/2. The output author
scalar slot uses the explicit centered coarse shift exactly once. -/
def scalarParentSlot (s:ActualSmoothOccupiedStep) (cutC:Paper.Lattice M)
    (u:Paper.Lattice N):Slot M :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  scalarRootSlot cutC (actualOrdinaryScalarParent (M:=M) s.L (u+c))

/-- Direct parent bank on the actual explicit own-root scalar input.
Each old centered root has one actual output parent; its own
unchanged diagonal path, numerical coefficient, weight and reads
remain distinct. Use only on these explicitly rooted diagonal
scalar banks, not arbitrary off-diagonal path matrices. -/
def explicitScalarParentBank (F:PathMatrix (Slot N) (Slot N))
    (s:ActualSmoothOccupiedStep) (cutF:Paper.Lattice N) (cutC:Paper.Lattice M):
    PathMatrix (Slot M) (Slot M) where
  Path i j := Σ u : {u:Paper.Lattice N//i=j ∧ scalarParentSlot s cutC u=i},
    F.Path (scalarRootSlot cutF u.val) (scalarRootSlot cutF u.val)
  finite i j := by
    classical
    letI : ∀u:{u:Paper.Lattice N//i=j ∧ scalarParentSlot s cutC u=i},
        Fintype (F.Path (scalarRootSlot cutF u.val) (scalarRootSlot cutF u.val)) :=
      fun u=>F.finite _ _
    infer_instance
  coef _ _ p := F.coef _ _ p.2
  weight _ _ p := F.weight _ _ p.2
  weight_nonneg _ _ p := F.weight_nonneg _ _ p.2

def explicitScalarParentReads (F:PathMatrix (Slot N) (Slot N))
    (s:ActualSmoothOccupiedStep) (cutF:Paper.Lattice N) (cutC:Paper.Lattice M)
    (rF:∀i j,F.Path i j→List Read)(i j:Slot M)
    (p:(explicitScalarParentBank F s cutF cutC).Path i j):List Read :=
  rF (scalarRootSlot cutF p.1.val) (scalarRootSlot cutF p.1.val) p.2

/-- Exact finite dependent reindex: each old own root and each old
rooted path occurs once under its unique literal new parent. -/
def explicitScalarParentLabelEquiv (F:PathMatrix (Slot N) (Slot N))
    (s:ActualSmoothOccupiedStep) (cutF:Paper.Lattice N) (cutC:Paper.Lattice M):
    (Σ i:Slot M,(explicitScalarParentBank F s cutF cutC).Path i i) ≃
      (Σ u:Paper.Lattice N,F.Path (scalarRootSlot cutF u) (scalarRootSlot cutF u)) where
  toFun p := ⟨p.2.1.val,p.2.2⟩
  invFun p := ⟨scalarParentSlot s cutC p.1,⟨⟨p.1,⟨rfl,rfl⟩⟩,p.2⟩⟩
  left_inv p := by
    rcases p with ⟨i,⟨⟨u,hu⟩,q⟩⟩
    rcases hu with ⟨_,hi⟩
    subst i
    rfl
  right_inv p := by rcases p with ⟨u,q⟩; rfl

def explicitScalarRootedSum (F:PathMatrix (Slot N) (Slot N))
    (cut:Paper.Lattice N):ℂ :=
  ∑u:Paper.Lattice N, by
    letI := F.finite (scalarRootSlot cut u) (scalarRootSlot cut u)
    exact ∑p,F.coef (scalarRootSlot cut u) (scalarRootSlot cut u) p

/-- Direct parent trace is the sum of the original explicit rooted
old scalar paths, each once, at exactly the measurement parent. -/
theorem explicitScalarParentTraceRooted (F:PathMatrix (Slot N) (Slot N))
    (s:ActualSmoothOccupiedStep) (cutF:Paper.Lattice N) (cutC:Paper.Lattice M):
    Matrix.trace (signed (explicitScalarParentBank F s cutF cutC)) =
      explicitScalarRootedSum F cutF := by
  classical
  let P:=explicitScalarParentBank F s cutF cutC
  letI : ∀i:Slot M,Fintype (P.Path i i):=fun i=>P.finite i i
  letI : ∀u:Paper.Lattice N,Fintype (F.Path (scalarRootSlot cutF u) (scalarRootSlot cutF u)):=
    fun u=>F.finite _ _
  let e:=explicitScalarParentLabelEquiv F s cutF cutC
  change (∑i:Slot M,∑p:P.Path i i,P.coef i i p)=_
  calc
    _ = ∑p:(Σi:Slot M,P.Path i i),P.coef p.1 p.1 p.2 := by
      rw [Fintype.sum_sigma]
    _ = ∑p:(Σu:Paper.Lattice N,F.Path (scalarRootSlot cutF u) (scalarRootSlot cutF u)),
      F.coef _ _ p.2 := by
      exact e.sum_comp (fun p=>F.coef (scalarRootSlot cutF p.1) (scalarRootSlot cutF p.1) p.2)
    _ = _ := by rw [Fintype.sum_sigma]; rfl

variable {q : ℕ}
variable (s : ActualSmoothOccupiedStep) (cutF : Paper.Lattice N) (cutC : Paper.Lattice M)
variable (Fσ Vstar : Paper.GaugeField N)
variable (regionOf : ActualMidStoredLink432 N→Option (Fin q))
variable (rF rVs query : ActualStationaryLink N→List Read)

def explicitRegionalI (stage : ℕ) : PathMatrix (Slot N) (Slot N) :=
  let c : Paper.Lattice N := fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let old : Paper.GaugeField N := fun e =>
    actualHybridMidField432 Fσ Vstar regionOf stage (e.1+c,e.2)
  explicitIBank B old keepR keepJ cutF 1 a gaugeHs σ

def explicitRegionalReads (stage : ℕ) (i j : Slot N)
    (p : (explicitRegionalI B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf stage).Path i j) :
    List Read :=
  let c : Paper.Lattice N := fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let old : Paper.GaugeField N := fun e =>
    actualHybridMidField432 Fσ Vstar regionOf stage (e.1+c,e.2)
  let rr:=actualOldHybridSignReadMap432 rF rVs query regionOf stage
  let rOld : ActualStationaryLink N→List Read := fun e=>rr (e.1+c,e.2)
  explicitIReads B old rOld keepR keepJ cutF 1 a gaugeHs σ i j p

local notation "I" stage => explicitRegionalI B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf stage

/-- Original ordered regional difference: same finite base label,
both endpoint reads, one zero-letter SL occurrence per region/root. -/
def regionalFineDifference (j : Fin q) : PathMatrix (Slot N) (Slot N) where
  Path i k := (I (j.val+1)).Path i k
  finite i k := (I (j.val+1)).finite i k
  coef i k p := (I j.val).coef i k p-(I (j.val+1)).coef i k p
  weight i k p := (I (j.val+1)).weight i k p
  weight_nonneg i k p := (I (j.val+1)).weight_nonneg i k p

def regionalFineReads (j : Fin q) (i k : Slot N)
    (p : (regionalFineDifference B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf j).Path i k) :
    List Read :=
  explicitRegionalReads B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf rF rVs query j.val i k p ++
    explicitRegionalReads B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf rF rVs query (j.val+1) i k p

def regionalParentDifference (j : Fin q) : PathMatrix (Slot M) (Slot M) :=
  explicitScalarParentBank
    (regionalFineDifference B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf j)
    s cutF cutC

local notation "RP" j => regionalParentDifference B keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf j

def regionalClosedScalarBank : PathMatrix (Slot M) (Slot M) where
  Path i k := Σ j : Fin q,(RP j).Path i k
  finite i k := by
    letI : ∀ j : Fin q,Fintype ((RP j).Path i k) := fun j=>(RP j).finite i k
    infer_instance
  coef i k p := (RP p.1).coef i k p.2
  weight i k p := (RP p.1).weight i k p.2
  weight_nonneg i k p := (RP p.1).weight_nonneg i k p.2

def regionalClosedScalarReads (i k : Slot M)
    (p : (regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf).Path i k) :
    List Read :=
  regionalFineReads B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf rF rVs query
    p.1 (scalarRootSlot cutF p.2.1.val) (scalarRootSlot cutF p.2.1.val) p.2.2

/- The explicit parent trace reindex above is a source candidate pending
strict replay. No imported historical parent theorem is used. -/
theorem regionalFineDifference_signed (j : Fin q) :
    signed (regionalFineDifference B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf j) =
      signed (I j.val)-signed (I (j.val+1)) := by
  classical
  ext x y
  simp [signed,regionalFineDifference,Finset.sum_sub_distrib]

theorem regionalClosedScalar_signed :
    signed (regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf) =
      ∑ j : Fin q,signed (RP j) := by
  classical
  ext x y
  simp [signed,regionalClosedScalarBank,Fintype.sum_sigma]

theorem regionalParentTraceRooted (j:Fin q) :
    Matrix.trace (signed (RP j)) =
      explicitScalarRootedSum (regionalFineDifference B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf j) cutF:=
  explicitScalarParentTraceRooted _ _ _ _

theorem regionalFineDifference_rootedSum (j:Fin q) :
    explicitScalarRootedSum (regionalFineDifference B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf j) cutF =
      explicitScalarRootedSum (I j.val) cutF-explicitScalarRootedSum (I (j.val+1)) cutF := by
  classical
  simp [explicitScalarRootedSum,regionalFineDifference,Finset.sum_sub_distrib]

theorem regionalClosedTraceTelescopeRooted :
    Matrix.trace (signed (regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf)) =
      explicitScalarRootedSum (I 0) cutF-explicitScalarRootedSum (I q) cutF := by
  rw [regionalClosedScalar_signed,Matrix.trace_sum]
  simp_rw [regionalParentTraceRooted,regionalFineDifference_rootedSum]
  exact finiteRegionTraceTelescope (q:=q) (fun j=>explicitScalarRootedSum (I j) cutF)

/-- Original finite scalar exponent ledger, with only the canonical
R bank changed. The actual same-wave contour and original raw Scl
must be assembled from the same measured physical refit source. -/
def explicitPositiveScalarBank
    (A Aflat : ActualRootContourPathFamily (SpinCompression N M) Read)
    (shape : ∀ i,(A.bank 0).Path i i≃(Aflat.bank 0).Path i i)
    (keepLog : Finset (ActualPhysicalContourRootKey A))
    (Scl Iin : PathMatrix (Slot M) (Slot M))
    (Rout : ActualStationaryScalarTensor M) (W : Paper.GaugeField M)
    (keepRo : Finset (ScalarRootKey M)) (keepJo : Finset (UnitRootKey M))
    (gaugeOut : List ActualOrdinaryHistoryStep) (σout lo hi : ℝ) :
    PathMatrix (Slot M) (Slot M) :=
  let R:=explicitRBank Rout W keepRo cutC s.L a
  let J:=explicitJBank W keepJo cutC s.L a gaugeOut σout
  let Log:=actualPhysicalContourScalarFiniteBank A Aflat shape s.L cutC lo hi keepLog
  addPath (actualStationaryPositiveScalarPath432 R J Log Scl (candidateUf Rout:ℂ))
    (scalePath (-1) Iin)

def explicitPositiveScalarReads
    (A Aflat : ActualRootContourPathFamily (SpinCompression N M) Read)
    (shape : ∀ i,(A.bank 0).Path i i≃(Aflat.bank 0).Path i i)
    (keepLog : Finset (ActualPhysicalContourRootKey A))
    (Scl Iin : PathMatrix (Slot M) (Slot M))
    (Rout : ActualStationaryScalarTensor M) (W : Paper.GaugeField M)
    (keepRo : Finset (ScalarRootKey M)) (keepJo : Finset (UnitRootKey M))
    (gaugeOut : List ActualOrdinaryHistoryStep) (σout lo hi : ℝ)
    (rW : ActualStationaryLink M→List Read)
    (rCl : ∀ i j,Scl.Path i j→List Read)
    (rI : ∀ i j,Iin.Path i j→List Read)
    (i j : Slot M)
    (p : (explicitPositiveScalarBank a s cutC A Aflat shape keepLog Scl Iin
      Rout W keepRo keepJo gaugeOut σout lo hi).Path i j) : List Read :=
  match p with
  | .inl (.inl (.inl (.inl k)))=>explicitRReads Rout W rW keepRo cutC s.L a i j k
  | .inl (.inl (.inl (.inr k)))=>explicitJReads W rW keepJo cutC s.L a gaugeOut σout i j k
  | .inl (.inl (.inr k))=>
      (A.bank 0).reads k.val.val.1 k.val.val.1 k.val.val.2 ++
      (Aflat.bank 0).reads k.val.val.1 k.val.val.1 (shape k.val.val.1 k.val.val.2)
  | .inl (.inr k)=>rCl i j k
  | .inr k=>rI i j k

end Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
end
