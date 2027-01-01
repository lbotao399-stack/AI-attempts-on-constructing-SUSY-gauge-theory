import Step05ActualFirstCorrectedVariablePrimitiveReadAgreement432
import Step05ActualFirstOriginalPrimitiveLiteralLabels432

/-! Actual identical selected first corrected W/X/Us path labels.
The flat reference is the literal same free bank; native checked
composition label identity plus actual primitive identity removes
the auxiliary hflat in the prior path relation. No equal signed
matrix or newly chosen correspondence. -/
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

local notation "sLit"=>actualFirstVariableSmoothLiteralLabels432 (M:=M) X X' cutF rX 1 a hx L m
local notation "pLit"=>actualFirstBareColorProjectionLiteralLabels432 W W' cutF rW 1 a hw
local notation "hLit"=>actualFirstVariableBandProjectionLiteralLabels432 Us Us' cutC rC L a hu L m hL η K
local notation "iLit"=>(literal_refl ActualCountableColorPath.one)
local notation "aLit"=>fun ζ=>actualFirstVariableCorrectorLiteralLabels432 (M:=M) X X' cutF rX a hx L m hL ζ
local notation "Raw"=>fun z ζ=>actualFirstVariableCorrectedPairProduct L m hL W X Us cutF cutC η K a rW rX rC z ζ
local notation "Raw'"=>fun z ζ=>actualFirstVariableCorrectedPairProduct L m hL W' X' Us' cutF cutC η K a rW rX rC z ζ
local notation "RawRead"=>actualFirstCorrectedRawProductReadAgreement432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu

theorem actualFirstCorrectedRawProductLiteralLabels432(z ζ:ℂ):LiteralLabels (RawRead z ζ):=
  literal_mul (literal_add (literal_gram sLit pLit iLit hLit z)
    (literal_scale (-ζ) (literal_refl _))) (aLit ζ)

theorem actualFirstCorrectedFlatReadSameLabel432(z ζ:ℂ)(i j:SpinCompression N M)
    (p:(Raw z ζ).raw.Path i j):
    (Raw z ζ).flat.coeff i j ((Raw z ζ).shape i j p)=
      (Raw' z ζ).flat.coeff i j ((Raw' z ζ).shape i j ((RawRead z ζ).shape i j p)):=by
  have he:=eq_of_heq ((actualFirstCorrectedRawProductLiteralLabels432 L m hL W W' X X' Us Us'
    cutF cutC η K a rW rX rC hw hx hu z ζ).labels i j p)
  rw [he]
  rfl

def actualFirstCorrectedResidualLiteralRead432(z ζ:ℂ):=
  actualFirstCorrectedResidualReadAgreement432 L m hL W W' X X' Us Us'
    cutF cutC η K a rW rX rC hw hx hu z ζ
    (actualFirstCorrectedFlatReadSameLabel432 L m hL W W' X X' Us Us'
      cutF cutC η K a rW rX rC hw hx hu z ζ)

theorem actualFirstCorrectedResidualLiteralLabels432(z ζ:ℂ):
    LiteralLabels (actualFirstCorrectedResidualLiteralRead432 L m hL W W' X X' Us Us'
      cutF cutC η K a rW rX rC hw hx hu z ζ):=
  ⟨(actualFirstCorrectedRawProductLiteralLabels432 L m hL W W' X X' Us Us'
      cutF cutC η K a rW rX rC hw hx hu z ζ).types,
    (actualFirstCorrectedRawProductLiteralLabels432 L m hL W W' X X' Us Us'
      cutF cutC η K a rW rX rC hw hx hu z ζ).labels⟩

local notation "ERead"=>actualFirstCorrectedResidualLiteralRead432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu
local notation "ELit"=>actualFirstCorrectedResidualLiteralLabels432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu

def actualFirstCorrectedResolventLiteralRead432(z ζ:ℂ):=
  actualFirstCorrectedResolventReadAgreement432 L m hL W W' X X' Us Us'
    cutF cutC η K a rW rX rC hx z ζ (ERead z ζ)

theorem actualFirstCorrectedResolventLiteralLabels432(z ζ:ℂ):
    LiteralLabels (actualFirstCorrectedResolventLiteralRead432 L m hL W W' X X' Us Us'
      cutF cutC η K a rW rX rC hw hx hu z ζ):=
  literal_mul (aLit ζ) (literal_series (fun _=>1) (fun j=>literal_pow (ELit z ζ) j))

local notation "RRead"=>actualFirstCorrectedResolventLiteralRead432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu
local notation "RLit"=>actualFirstCorrectedResolventLiteralLabels432 L m hL W W' X X' Us Us'
  cutF cutC η K a rW rX rC hw hx hu

def actualFirstCorrectedKTLiteralRead432(z:ℂ):=
  actualFirstCorrectedKTReadAgreement432 L m hL W W' X X' Us Us'
    cutF cutC η K a rW rX rC hw hx hu z (RRead z 0)

theorem actualFirstCorrectedKTLiteralLabels432(z:ℂ):
    LiteralLabels (actualFirstCorrectedKTLiteralRead432 L m hL W W' X X' Us Us'
      cutF cutC η K a rW rX rC hw hx hu z):=
  literal_KT sLit pLit iLit hLit (RLit z 0) z

/-- The actual literal corrected contour path shape is independent of ζ;
same physical W,X,Us and same fixed root, no independent flat fit. -/
def actualFirstCorrectedContourLiteralRead432(z:ℂ):
    ActualRootContourReadAgreement432
      (actualFirstVariableCorrectedContour L m hL W X Us cutF cutC η K a rW rX rC z)
      (actualFirstVariableCorrectedContour L m hL W' X' Us' cutF cutC η K a rW rX rC z) agree where
  atZero:=RRead z 0
  atValue:=RRead z
  transportA _ _ _ _:=rfl
  commute ζ i j p:=by
    rw [eq_of_heq ((RLit z ζ).labels i j p),eq_of_heq ((RLit z 0).labels i j p)]
    rfl

end Step17Source.Occupied.Marked
