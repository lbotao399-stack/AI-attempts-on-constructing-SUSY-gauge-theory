import B7ActualFirstVariableCorrectedHeldWick432
import ActualOldFirstPrimitivePathRelation432
import ActualOldGroupedDifferenceReadAgreement432
import ActualRootContourPathReadAgreement432

/-! Actual first corrected VARIABLE-m full numerical path-read
source. W compatible P0 and X physical raw column are separate,
incoming Vs P1 independent. Reuse the original exact actual
primitive path/Gram/KT/grouped correction/contour locality,
not old same-X endpoints or a signed matrix equality.
The literal common raw/flat label identity is named below. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (L m:ℕ)(hL:0<L)
variable (W W' X X' Vs Vs':Paper.GaugeField N)(Us Us':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rW rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hw:∀e,(∀b∈rW e,agree b)→W e=W' e)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vs e=Vs' e)
variable (hu:∀e,(∀b∈rC e,agree b)→Us e=Us' e)

local notation "sRead"=>actualFirstVariableSmoothReadAgreement432 (M:=M) X X' cutF rX 1 a hx L m
local notation "pRead"=>actualOldBareColorProjectionReadAgreement432 W W' cutF rW 1 a hw
local notation "hRead"=>actualFirstVariableBandProjectionReadAgreement432 Us Us' cutC rC L a hu L m hL η K
local notation "iRead"=>(refl ActualCountableColorPath.one)
local notation "aRead"=>fun ζ=>actualFirstVariableCorrectorReadAgreement432
  (M:=M) X X' cutF rX a hx L m hL ζ

def actualFirstCorrectedRawProductReadAgreement432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualFirstVariableCorrectedPairProduct L m hL W X Us cutF cutC η K a rW rX rC z ζ).raw
      (actualFirstVariableCorrectedPairProduct L m hL W' X' Us' cutF cutC η K a rW rX rC z ζ).raw agree:=
  ((sRead.gram pRead iRead hRead z).add (iRead.scale (-ζ))).mul (aRead ζ)

local notation "Raw"=>fun z ζ=>actualFirstVariableCorrectedPairProduct L m hL W X Us cutF cutC η K a rW rX rC z ζ
local notation "Raw'"=>fun z ζ=>actualFirstVariableCorrectedPairProduct L m hL W' X' Us' cutF cutC η K a rW rX rC z ζ
local notation "RawRead"=>actualFirstCorrectedRawProductReadAgreement432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu

def actualFirstCorrectedResidualReadAgreement432(z ζ:ℂ)
    (hflat:∀i j p,(Raw z ζ).flat.coeff i j ((Raw z ζ).shape i j p)=
      (Raw' z ζ).flat.coeff i j ((Raw' z ζ).shape i j ((RawRead z ζ).shape i j p))):
    ActualCountablePathReadAgreement432
      (actualFirstVariableCorrectedResidual L m hL W X Us cutF cutC η K a rW rX rC z ζ)
      (actualFirstVariableCorrectedResidual L m hL W' X' Us' cutF cutC η K a rW rX rC z ζ) agree:=
  actualOldCompressionResidualReadAgreement432 _ _ L X X' rX a agree (RawRead z ζ) hflat hx

def actualFirstCorrectedResolventReadAgreement432(z ζ:ℂ)
    (hE:ActualCountablePathReadAgreement432
      (actualFirstVariableCorrectedResidual L m hL W X Us cutF cutC η K a rW rX rC z ζ)
      (actualFirstVariableCorrectedResidual L m hL W' X' Us' cutF cutC η K a rW rX rC z ζ) agree):
    ActualCountablePathReadAgreement432
      (actualFirstVariableCorrectedResolvent L m hL W X Us cutF cutC η K a rW rX rC z ζ)
      (actualFirstVariableCorrectedResolvent L m hL W' X' Us' cutF cutC η K a rW rX rC z ζ) agree:=
  (aRead ζ).mul (series (fun _=>1) (fun j=>hE.pow j))

def actualFirstCorrectedKTReadAgreement432(z:ℂ)
    (hZ:ActualCountablePathReadAgreement432
      (actualFirstVariableCorrectedResolvent L m hL W X Us cutF cutC η K a rW rX rC z 0)
      (actualFirstVariableCorrectedResolvent L m hL W' X' Us' cutF cutC η K a rW rX rC z 0) agree):
    ActualCountablePathReadAgreement432
      (actualFirstVariableCorrectedKT L m hL W X Us cutF cutC η K a rW rX rC z)
      (actualFirstVariableCorrectedKT L m hL W' X' Us' cutF cutC η K a rW rX rC z) agree:=
  sRead.KT pRead iRead hRead hZ z

local notation "KT"=>fun z=>actualFirstVariableCorrectedKT L m hL W X Us cutF cutC η K a rW rX rC z
local notation "KT'"=>fun z=>actualFirstVariableCorrectedKT L m hL W' X' Us' cutF cutC η K a rW rX rC z
local notation "RawW"=>fun z=>actualFirstVariableCorrectedWickRaw L m hL W X Us cutF cutC η K a rW rX rC z
local notation "RawW'"=>fun z=>actualFirstVariableCorrectedWickRaw L m hL W' X' Us' cutF cutC η K a rW rX rC z
local notation "Flat"=>actualFirstVariableCorrectedWickRaw L m hL (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rW rX rC 0
local notation "Sharp"=>fun z=>actualFirstVariableCorrectedSharpWickDistinctP1 L m hL W X Vs Us cutF cutC
  η K a rW rX rVs rC z
local notation "Sharp'"=>fun z=>actualFirstVariableCorrectedSharpWickDistinctP1 L m hL W' X' Vs' Us' cutF cutC
  η K a rW rX rVs rC z

def actualFirstCorrectedM0ReadAgreement432(z:ℂ)
    (hk:ActualCountablePathReadAgreement432 (KT z) (KT' z) agree):
    ActualCountablePathReadAgreement432 (Sharp z).M0 (Sharp' z).M0 agree:=
  sRead.internal iRead hk z

def actualFirstCorrectedEpRawReadAgreement432(z:ℂ)
    (hk:ActualCountablePathReadAgreement432 (KT z) (KT' z) agree):
    ActualCountablePathReadAgreement432 (RawW z).Ep (RawW' z).Ep agree:=
  sRead.particleEnd hk z

def actualFirstCorrectedEhRawReadAgreement432(z:ℂ)
    (hk:ActualCountablePathReadAgreement432 (KT z) (KT' z) agree):
    ActualCountablePathReadAgreement432 (RawW z).Eh (RawW' z).Eh agree:=
  sRead.holeEnd iRead hRead hk z

def actualFirstCorrectedP1ReadAgreement432(z:ℂ):
    ActualCountablePathReadAgreement432 (Sharp z).P (Sharp' z).P agree:=
  actualOldBareColorProjectionReadAgreement432 Vs Vs' cutF rVs 1 a hvs

def actualFirstCorrectedEpSharpReadAgreement432(z:ℂ)
    (hr:ActualCountablePathReadAgreement432 (RawW z).Ep (RawW' z).Ep agree)
    (hflat:∀i j p,Flat.Ep.coeff i j p=Flat.Ep.coeff i j (hr.shape i j p)):
    ActualCountablePathReadAgreement432 (Sharp z).Ep (Sharp' z).Ep agree:=
  (actualFirstVariableParticleReadAgreement432 X X' cutF rX a hx L m hL).add
    (actualOldGroupedEndReadAgreement432 _ _ _ _ (fun _ _=>Equiv.refl _)
      (fun _ _=>Equiv.refl _) (fun i=>actualSmoothRoot L i.1) X X' rX a agree hr hflat hx)

def actualFirstCorrectedEhSharpReadAgreement432(z:ℂ)
    (hr:ActualCountablePathReadAgreement432 (RawW z).Eh (RawW' z).Eh agree)
    (hflat:∀i j p,Flat.Eh.coeff i j p=Flat.Eh.coeff i j (hr.shape i j p)):
    ActualCountablePathReadAgreement432 (Sharp z).Eh (Sharp' z).Eh agree:=
  (actualFirstVariableHoleReadAgreement432 X X' cutF rX a hx L m hL).add
    (actualOldGroupedEndReadAgreement432 _ _ _ _ (fun _ _=>Equiv.refl _)
      (fun _ _=>Equiv.refl _) Prod.fst X X' rX a agree hr hflat hx)

end Step17Source.Occupied.Marked
