import ActualOriginalVariableWholeWickAgreementJan02
import ActualOriginalMeasuredVariableGraphJan02

/-! Immutable zero-wave flat coefficient receipts. A graph may
vary on held physical gauge links, but the same prior measured
labels with value zero have a global coefficient agreement.
All label-shape recursions are independent of coefficients.
Source candidate, pending strict native replay. -/
noncomputable section
namespace Step17Source.Occupied.OriginalImmutableFlatAgreementJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalVariablePathAgreementJan02
open Step17Source.Occupied.OriginalVariableWholeWickAgreementJan02
open ActualCountablePathReadAgreement432

variable {I J Read:Type}{agree:Read→Prop}

/-- Same prior graph label equivalence, every lift/read/weight
unchanged. Coefficients are literally zero, so no held-token
value assumption is needed on the flat coefficient. -/
def flatZeroGraphAgreement {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 (A.scale 0) (B.scale 0) (fun _=>True) where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads:=h.sameReads
  sameWeight:=h.sameWeight
  coefficient _ _ _ _:=by simp [ActualCountableColorPath.scale]

def unconditionalCoefficient {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B (fun _=>True))
    (i:I)(j:J)(p:A.Path i j): A.coeff i j p=B.coeff i j (h.shape i j p) :=
  h.coefficient i j p (fun _ _=>True.intro)

variable {N M:ℕ+}
variable (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rF rX:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hg:ActualCountablePathReadAgreement432 Gin Gin' agree)

local notation "flatF" => (fun _=>1 : Paper.GaugeField N)
local notation "flatC" => (fun _=>1 : Paper.GaugeField M)

/-- Direct flat compression product at zero wave. This is the
NUMERICAL original F.flat, not a new contour fit. -/
def actualFlatRawProductAgreement (ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionPairedProduct step tail flatF flatF flatC
        cutF cutC η K a rF rX rC (Gin.scale 0) 0 ζ).raw
      (actualHistoryOrdinaryCompressionPairedProduct step tail flatF flatF flatC
        cutF cutC η K a rF rX rC (Gin'.scale 0) 0 ζ).raw
      (fun _=>True) :=
  actualVariableRawProductAgreement step tail flatF flatF flatF flatF flatC flatC
    cutF cutC η K a rF rX rC (Gin.scale 0) (Gin'.scale 0)
    (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) (flatZeroGraphAgreement hg) 0 ζ

variable (F F' X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (hf:∀e,(∀b∈rF e,agree b)→F e=F' e)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)

/-- All fixed leaf shape functions are the identity; every
composition shape is a sum/product/sigma of these and the
same inherited graph label shape. Thus the complete raw and
direct flat expression shapes agree. No numerical assumption. -/
theorem actualRawFlatProductShape (z ζ:ℂ) i j p:
    (actualVariableRawProductAgreement step tail F F' X X' U U' cutF cutC η K a
       rF rX rC Gin Gin' hf hx hu hg z ζ).shape i j p =
    (actualFlatRawProductAgreement step tail cutF cutC η K a rF rX rC Gin Gin' hg ζ).shape i j p := by
  rfl

theorem actualRawFlatProductCoefficient (z ζ:ℂ):
    let A:=actualHistoryOrdinaryCompressionPairedProduct step tail F X U cutF cutC η K a rF rX rC Gin z ζ
    let A':=actualHistoryOrdinaryCompressionPairedProduct step tail F' X' U' cutF cutC η K a rF rX rC Gin' z ζ
    let h:=actualVariableRawProductAgreement step tail F F' X X' U U' cutF cutC η K a rF rX rC Gin Gin' hf hx hu hg z ζ
    ∀i j p,A.flat.coeff i j (A.shape i j p)=
      A'.flat.coeff i j (A'.shape i j (h.shape i j p)) := by
  intro i j p
  have h := unconditionalCoefficient
    (actualFlatRawProductAgreement step tail cutF cutC η K a rF rX rC Gin Gin' hg ζ) i j p
  rw [←actualRawFlatProductShape step tail cutF cutC η K a rF rX rC Gin Gin' hg
      F F' X X' U U' hf hx hu z ζ i j p] at h
  exact h

/-- A complete actual variable raw-to-resolvent chart relation,
including the literal flat coefficient proof. -/
def actualVariableAllResolventAgreement (z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryCompressionResolventBank step tail F X U cutF cutC η K a rF rX rC Gin z ζ)
      (actualHistoryOrdinaryCompressionResolventBank step tail F' X' U' cutF cutC η K a rF rX rC Gin' z ζ) agree :=
  actualVariableResolventAgreement step tail F F' X X' U U' cutF cutC η K a rF rX rC Gin Gin' hx z ζ
    (actualVariableResidualAgreement step tail F F' X X' U U' cutF cutC η K a rF rX rC Gin Gin' hf hx hu hg z ζ
       (actualRawFlatProductCoefficient step tail cutF cutC η K a rF rX rC Gin Gin' hg F F' X X' U U' hf hx hu z ζ))


local notation "Hres" => actualVariableAllResolventAgreement step tail cutF cutC η K a rF rX rC Gin Gin' hg F F' X X' U U' hf hx hu

def actualVariableAllRawWickAgreement (z:ℂ):
    ActualPhysicalWickReadAgreement432
      (actualHistoryOrdinaryWickRaw step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryWickRaw step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree :=
  actualVariableRawWickAgreement step tail F F' X X' U U' cutF cutC η K a
    rF rX rC Gin Gin' hf hx hu hg z
    (actualVariableKTAgreement step tail F F' X X' U U' cutF cutC η K a
      rF rX rC Gin Gin' hf hx hu hg z (Hres z 0))

local notation "Hraw" => actualVariableAllRawWickAgreement step tail cutF cutC η K a rF rX rC Gin Gin' hg F F' X X' U U' hf hx hu

def actualFlatAllRawWickAgreement:
    ActualPhysicalWickReadAgreement432
      (actualHistoryOrdinaryWickRaw step tail flatF flatF flatC
        cutF cutC η K a rF rX rC (Gin.scale 0) 0)
      (actualHistoryOrdinaryWickRaw step tail flatF flatF flatC
        cutF cutC η K a rF rX rC (Gin'.scale 0) 0) (fun _=>True) :=
  actualVariableAllRawWickAgreement step tail cutF cutC η K a rF rX rC
    (Gin.scale 0) (Gin'.scale 0) (flatZeroGraphAgreement hg)
    flatF flatF flatF flatF flatC flatC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) 0

local notation "Hflat" => actualFlatAllRawWickAgreement step tail cutF cutC η K a rF rX rC Gin Gin' hg
local notation "Wflat" => actualHistoryOrdinaryWickRaw step tail flatF flatF flatC cutF cutC η K a rF rX rC (Gin.scale 0) 0
local notation "Wflat'" => actualHistoryOrdinaryWickRaw step tail flatF flatF flatC cutF cutC η K a rF rX rC (Gin'.scale 0) 0

theorem actualRawFlatEpShape (z:ℂ) i j p:
    (Hraw z).Ep.shape i j p=Hflat.Ep.shape i j p := by rfl

theorem actualRawFlatEhShape (z:ℂ) i j p:
    (Hraw z).Eh.shape i j p=Hflat.Eh.shape i j p := by rfl

theorem actualRawFlatEpCoeff (z:ℂ) i j p:
    Wflat.Ep.coeff i j p=Wflat'.Ep.coeff i j ((Hraw z).Ep.shape i j p) := by
  rw [actualRawFlatEpShape]
  exact unconditionalCoefficient Hflat.Ep i j p

theorem actualRawFlatEhCoeff (z:ℂ) i j p:
    Wflat.Eh.coeff i j p=Wflat'.Eh.coeff i j ((Hraw z).Eh.shape i j p) := by
  rw [actualRawFlatEhShape]
  exact unconditionalCoefficient Hflat.Eh i j p

variable (V V':Paper.GaugeField N)(rV:(Paper.Lattice N×Fin 4)→List Read)
variable (hv:∀e,(∀b∈rV e,agree b)→V e=V' e)

def actualVariableAllSharpWickAgreement (z:ℂ):
    ActualPhysicalWickReadAgreement432
      (actualHistoryOrdinaryWickSharpDistinctP1 step tail F X U cutF cutC η K a rF rX rC Gin V rV z)
      (actualHistoryOrdinaryWickSharpDistinctP1 step tail F' X' U' cutF cutC η K a rF rX rC Gin' V' rV z) agree :=
  actualVariableSharpWickAgreement step tail F F' X X' V V' U U' cutF cutC η K a
    rF rX rV rC Gin Gin' hx hv z (Hraw z)
      (actualRawFlatEpCoeff step tail cutF cutC η K a rF rX rC Gin Gin' hg F F' X X' U U' hf hx hu z)
      (actualRawFlatEhCoeff step tail cutF cutC η K a rF rX rC Gin Gin' hg F F' X X' U U' hf hx hu z)

def actualVariableAllContourAgreement (z:ℂ):
    ActualRootContourReadAgreement432
      (actualHistoryOrdinaryContour step tail F X U cutF cutC η K a rF rX rC Gin z)
      (actualHistoryOrdinaryContour step tail F' X' U' cutF cutC η K a rF rX rC Gin' z) agree :=
  actualVariableContourAgreement step tail F F' X X' U U' cutF cutC η K a rF rX rC Gin Gin' z
    (Hres z) (fun ζ i j p=>rfl)


variable (Gout Gout':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (hgo:ActualCountablePathReadAgreement432 Gout Gout' agree)

def actualVariableAllGraphRawAgreement (z:ℂ) :=
  actualVariableGraphRawAgreement step tail F F' X X' U U' cutF cutC η K a
    rF rX rC Gin Gin' hx hu Gout Gout' hgo z
    (actualVariableKTAgreement step tail F F' X X' U U' cutF cutC η K a
      rF rX rC Gin Gin' hf hx hu hg z (Hres z 0))

local notation "Hgraph" => actualVariableAllGraphRawAgreement step tail cutF cutC η K a rF rX rC Gin Gin' hg F F' X X' U U' hf hx hu Gout Gout' hgo

def actualFlatAllGraphRawAgreement :=
  actualVariableAllGraphRawAgreement step tail cutF cutC η K a rF rX rC
    (Gin.scale 0) (Gin'.scale 0) (flatZeroGraphAgreement hg)
    flatF flatF flatF flatF flatC flatC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (Gout.scale 0) (Gout'.scale 0) (flatZeroGraphAgreement hgo) 0

local notation "HFgraph" => actualFlatAllGraphRawAgreement step tail cutF cutC η K a rF rX rC Gin Gin' hg Gout Gout' hgo

theorem actualRawFlatGraphShape (z:ℂ) i j p:
    (Hgraph z).shape i j p=HFgraph.shape i j p := by rfl

def actualVariableAllGraphAgreement (z:ℂ):
    ActualCountablePathReadAgreement432
      (actualHistoryOrdinaryGraph step tail F X U cutF cutC η K a rF rX rC Gin Gout z)
      (actualHistoryOrdinaryGraph step tail F' X' U' cutF cutC η K a rF rX rC Gin' Gout' z) agree := by
  apply actualVariableGraphAgreement step tail F F' X X' U U' cutF cutC η K a
    rF rX rC Gin Gin' hx hu Gout Gout' hgo z
    (actualVariableKTAgreement step tail F F' X X' U U' cutF cutC η K a
      rF rX rC Gin Gin' hf hx hu hg z (Hres z 0))
  intro i j p
  have h := unconditionalCoefficient HFgraph i j p
  rw [←actualRawFlatGraphShape step tail cutF cutC η K a rF rX rC Gin Gin' hg F F' X X' U U' hf hx hu Gout Gout' hgo z i j p] at h
  exact h

end Step17Source.Occupied.OriginalImmutableFlatAgreementJan02
end
#print axioms Step17Source.Occupied.OriginalImmutableFlatAgreementJan02.flatZeroGraphAgreement
#print axioms Step17Source.Occupied.OriginalImmutableFlatAgreementJan02.actualRawFlatProductShape
#print axioms Step17Source.Occupied.OriginalImmutableFlatAgreementJan02.actualRawFlatProductCoefficient
#print axioms Step17Source.Occupied.OriginalImmutableFlatAgreementJan02.actualVariableAllResolventAgreement

#print axioms Step17Source.Occupied.OriginalImmutableFlatAgreementJan02.actualVariableAllSharpWickAgreement
#print axioms Step17Source.Occupied.OriginalImmutableFlatAgreementJan02.actualVariableAllContourAgreement

#print axioms Step17Source.Occupied.OriginalImmutableFlatAgreementJan02.actualVariableAllGraphAgreement
