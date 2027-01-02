import ActualExplicitStationaryPhysicalReadJan02
import ActualCorrectedRegionalClosedScalarJan02
import ActualOldStationaryScalarPairPhysicalRead432

/-! Selected closed scalar exponent bank for the explicit newly fitted
same-law reference. Every actual root label is retained; old unit
metric reads are original; regional comparisons retain both endpoint
records before original owner selection. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitSelectedScalarBankJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.OriginalCorrectedRegionalClosedScalarJan02
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
variable {N M : ℕ+} {Read : Type}

/-- Literal original closed scalar root slot helper. The old unit bank
uses this exact mapping; no new spin/color anchor is guessed. -/
def scalarRootSlot (cut u : Paper.Lattice N) : Slot N :=
  actualFirstStationaryScalarRootSlot cut u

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

/-- Reuse the literal original complete old unit bank and its
native read decoder, not a reconstructed alternative key. -/
def explicitJBank : PathMatrix (Slot N) (Slot N) :=
  actualOldStationaryScalarAveragedJBank432 gaugeHs σ U cut stride a keepJ

def explicitJReads (i j : Slot N)
    (p : (explicitJBank U keepJ cut stride a gaugeHs σ).Path i j) : List Read :=
  actualStationaryUnitHRead keepJ r p.val

def explicitIBank : PathMatrix (Slot N) (Slot N) :=
  addPath (explicitRBank B U keepR cut stride a)
    (scalePath (-(candidateUf B:ℂ)) (explicitJBank U keepJ cut stride a gaugeHs σ))

def explicitIReads (i j : Slot N)
    (p : (explicitIBank B U keepR keepJ cut stride a gaugeHs σ).Path i j) :
    List Read :=
  match p with
  | .inl x => explicitRReads B U r keepR cut stride a i j x
  | .inr y => explicitJReads U r keepJ cut stride a gaugeHs σ i j y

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
  actualOrdinaryScalarToParent
    (regionalFineDifference B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf j)
    s.L cutF cutC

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
    p.1 p.2.val.1 p.2.val.1 p.2.val.2

/-- Exact original physical parent root trace; no multiplicity
or pressure normalization changes when changing the finite R roster. -/
theorem regionalParentTrace (j : Fin q) :
    Matrix.trace (signed (RP j)) =
      Matrix.trace (signed (regionalFineDifference B keepR keepJ a gaugeHs σ s cutF Fσ Vstar regionOf j)) :=
  actualOrdinaryScalarParentTrace _ _ _ _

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

theorem regionalClosedTraceTelescope :
    Matrix.trace (signed (regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf)) =
      Matrix.trace (signed (I 0))-Matrix.trace (signed (I q)) := by
  classical
  rw [regionalClosedScalar_signed,Matrix.trace_sum]
  simp_rw [regionalParentTrace,regionalFineDifference_signed,Matrix.trace_sub]
  exact finiteRegionTraceTelescope (q:=q) (fun j=>Matrix.trace (signed (I j)))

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

end Step17Source.Occupied.ExplicitSelectedScalarBankJan02
end
