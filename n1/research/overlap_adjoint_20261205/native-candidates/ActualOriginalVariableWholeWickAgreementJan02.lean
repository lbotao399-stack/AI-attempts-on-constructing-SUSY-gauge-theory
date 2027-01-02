import ActualOriginalVariablePathAgreementJan02

/-! Literal variable-history full nine-bank same-read relation.
The actual prior stationary path receipt and the immutable zero
flat label matching are explicit, not a new equality of fitted
coefficients. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalVariablePathAgreementJan02
open ActualCountablePathReadAgreement432
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
variable (F F' X X' V V':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rF rX rV:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hf:∀e,(∀b∈rF e,agree b)→F e=F' e)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hv:∀e,(∀b∈rV e,agree b)→V e=V' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (hg:ActualCountablePathReadAgreement432 Gin Gin' agree)

local notation "S0" => actualHistoryOrdinaryColorS step X cutF a rX
local notation "S1" => actualHistoryOrdinaryColorS step X' cutF a rX
local notation "P0" => actualHistoryOrdinaryColorP tail F cutF η K a rF
local notation "P0'" => actualHistoryOrdinaryColorP tail F' cutF η K a rF
local notation "B0" => actualHistoryOrdinaryColorB tail F cutF η K a rF Gin
local notation "B0'" => actualHistoryOrdinaryColorB tail F' cutF η K a rF Gin'
local notation "H0" => actualHistoryOrdinaryColorH step tail U cutC η K a rC
local notation "H1" => actualHistoryOrdinaryColorH step tail U' cutC η K a rC
local notation "hS" => actualFirstVariableSmoothReadAgreement432 (M:=M)
  X X' cutF rX 1 a hx step.L (step.J-1)
local notation "hP" => variableBandProjectionAgreement F F' cutF rF 1 a hf tail η K
local notation "hH" => variableBandProjectionAgreement U U' cutC rC step.L a hu
  (step::tail) η K
local notation "hC0" => (((refl ActualCountableColorPath.one).add (hP.scale (-1))).mul hg).mul hP
local notation "hB" => (refl ActualCountableColorPath.one).add hC0

def actualVariableRawProductAgreement (z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionPairedProduct step tail F X U cutF cutC η K a
        rF rX rC Gin z ζ).raw
      (actualHistoryOrdinaryCompressionPairedProduct step tail F' X' U' cutF cutC η K a
        rF rX rC Gin' z ζ).raw agree :=
  ((hS.gram hP hB hH z).add ((refl ActualCountableColorPath.one).scale (-ζ))).mul
    (variableCorrectorAgreement X X' cutF rX a hx step tail ζ)

/-- On prior graph labels, the prior chronological agreement
keeps the original flat matched coefficient after scaling to zero.
For the complete product this is the literal paired label receipt,
not a bound on the interacting field. -/
def actualVariableResidualAgreement (z ζ:ℂ)
    (hflat:let A:=actualHistoryOrdinaryCompressionPairedProduct step tail F X U cutF cutC η K a rF rX rC Gin z ζ
      let A':=actualHistoryOrdinaryCompressionPairedProduct step tail F' X' U' cutF cutC η K a rF rX rC Gin' z ζ
      let h:=actualVariableRawProductAgreement step tail F F' X X' U U' cutF cutC η K a rF rX rC Gin Gin' hf hx hu hg z ζ
      ∀i j p,A.flat.coeff i j (A.shape i j p)=
        A'.flat.coeff i j (A'.shape i j (h.shape i j p))):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionResidualBank step tail F X U cutF cutC η K a rF rX rC Gin z ζ)
      (actualHistoryOrdinaryCompressionResidualBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z ζ) agree :=
  actualOldCompressionResidualReadAgreement432 _ _ step.L X X' rX a agree
    (actualVariableRawProductAgreement step tail F F' X X' U U' cutF cutC η K a rF rX rC Gin Gin' hf hx hu hg z ζ)
    hflat hx

def actualVariableResolventAgreement (z ζ:ℂ)
    (hE:ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionResidualBank step tail F X U cutF cutC η K a rF rX rC Gin z ζ)
      (actualHistoryOrdinaryCompressionResidualBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z ζ) agree):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionResolventBank step tail F X U cutF cutC η K a rF rX rC Gin z ζ)
      (actualHistoryOrdinaryCompressionResolventBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z ζ) agree :=
  (variableCorrectorAgreement X X' cutF rX a hx step tail ζ).mul
    (series (fun _=>1) (fun j=>hE.pow j))

def actualVariableKTAgreement (z:ℂ)
    (hZ:ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionResolventBank step tail F X U cutF cutC η K a rF rX rC Gin z 0)
      (actualHistoryOrdinaryCompressionResolventBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z 0) agree):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionKTBank step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryCompressionKTBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree :=
  hS.KT hP hB hH hZ z

def actualVariableRawWickAgreement (z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionKTBank step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryCompressionKTBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree):
    ActualPhysicalWickReadAgreement432
      (actualHistoryOrdinaryWickRaw step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryWickRaw step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree :=
  actualBuildPhysicalWickReadAgreement432 hS hB hP hH hKT z

local notation "Wflat" => actualHistoryOrdinaryWickRaw step tail (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rF rX rC (Gin.scale 0) 0
local notation "Wflat'" => actualHistoryOrdinaryWickRaw step tail (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rF rX rC (Gin'.scale 0) 0

def actualVariableSharpWickAgreement (z:ℂ)
    (hraw:ActualPhysicalWickReadAgreement432
      (actualHistoryOrdinaryWickRaw step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryWickRaw step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree)
    (hEp:∀i j p,Wflat.Ep.coeff i j p=Wflat'.Ep.coeff i j (hraw.Ep.shape i j p))
    (hEh:∀i j p,Wflat.Eh.coeff i j p=Wflat'.Eh.coeff i j (hraw.Eh.shape i j p)):
    ActualPhysicalWickReadAgreement432
      (actualHistoryOrdinaryWickSharpDistinctP1 step tail F X U cutF cutC η K a rF rX rC Gin V rV z)
      (actualHistoryOrdinaryWickSharpDistinctP1 step tail F' X' U' cutF cutC η K a rF rX rC Gin' V' rV z) agree := by
  let h1:=variableBandProjectionAgreement V V' cutF rV 1 a hv tail η K
  unfold actualHistoryOrdinaryWickSharpDistinctP1
  refine ⟨hraw.plus,hraw.J,hraw.minus,h1,(refl _).add (h1.scale (-1)),
    hraw.M0,hraw.Mc,?_,?_⟩
  · exact (variableParticleAgreement X X' cutF rX a hx step tail).add
      (actualOldGroupedEndReadAgreement432 _ _ Wflat.Ep Wflat'.Ep
        (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _)
        (fun i=>actualSmoothRoot step.L i.1) X X' rX a agree hraw.Ep hEp hx)
  · exact (variableHoleAgreement X X' cutF rX a hx step tail).add
      (actualOldGroupedEndReadAgreement432 _ _ Wflat.Eh Wflat'.Eh
        (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _)
        Prod.fst X X' rX a agree hraw.Eh hEh hx)


/-- Same literal resolvent branch at each actual contour argument;
its label transport commutes with the zero-argument shape. -/
def actualVariableContourAgreement (z:ℂ)
    (hz:∀ζ,ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionResolventBank step tail F X U cutF cutC η K a rF rX rC Gin z ζ)
      (actualHistoryOrdinaryCompressionResolventBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z ζ) agree)
    (hshape:∀ζ i j p,(hz ζ).shape i j p=(hz 0).shape i j p):
    ActualRootContourReadAgreement432
      (actualHistoryOrdinaryContour step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryContour step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree where
  atZero:=hz 0
  atValue:=hz
  transportA _ _ _ _:=rfl
  commute ζ i j p:=hshape ζ i j p

variable (Gout Gout':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (hgo:ActualCountablePathReadAgreement432 Gout Gout' agree)

local notation "hCO" => (((refl ActualCountableColorPath.one).add (hH.scale (-1))).mul hgo).mul hH

def actualVariableGraphRawAgreement (z:ℂ)
    (hk:ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionKTBank step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryCompressionKTBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree):
    ActualCountablePathReadAgreement432
      (actualColorOutputGraph S0 H0 (actualColorStationaryC Gout H0)
        (actualHistoryOrdinaryCompressionKTBank step tail F X U cutF cutC η K a rF rX rC Gin z) z)
      (actualColorOutputGraph S1 H1 (actualColorStationaryC Gout' H1)
        (actualHistoryOrdinaryCompressionKTBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) z) agree :=
  hS.outGraph hH hCO hk z

local notation "HGflat" => actualHistoryOrdinaryColorH step tail (fun _=>1) cutC η K a rC
local notation "SGflat" => actualHistoryOrdinaryColorS step (fun _=>1) cutF a rX
local notation "Gflat" => actualColorOutputGraph SGflat HGflat
  (actualColorStationaryC (Gout.scale 0) HGflat)
  (actualHistoryOrdinaryCompressionKTBank step tail (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rF rX rC (Gin.scale 0) 0) 0
local notation "Gflat'" => actualColorOutputGraph SGflat HGflat
  (actualColorStationaryC (Gout'.scale 0) HGflat)
  (actualHistoryOrdinaryCompressionKTBank step tail (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rF rX rC (Gin'.scale 0) 0) 0

def actualVariableGraphAgreement (z:ℂ)
    (hk:ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionKTBank step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryCompressionKTBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree)
    (hflat:let h:=actualVariableGraphRawAgreement step tail F F' X X' U U' cutF cutC η K a
      rF rX rC Gin Gin' hx hu Gout Gout' hgo z hk
      ∀i j p,Gflat.coeff i j p=Gflat'.coeff i j (h.shape i j p)):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryGraph step tail F X U cutF cutC η K a rF rX rC Gin Gout z)
      (actualHistoryOrdinaryGraph step tail F' X' U' cutF cutC η K a rF rX rC Gin' Gout' z) agree :=
  actualOldGroupedOutputGraphReadAgreement432 _ _ Gflat Gflat'
    (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _) step.L U U' rC a agree
    (actualVariableGraphRawAgreement step tail F F' X X' U U' cutF cutC η K a
      rF rX rC Gin Gin' hx hu Gout Gout' hgo z hk) hflat hu

end Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02
end
#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableRawProductAgreement
#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableResidualAgreement
#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableResolventAgreement
#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableKTAgreement
#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableRawWickAgreement
#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableSharpWickAgreement

#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableContourAgreement
#print axioms Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02.actualVariableGraphAgreement
