import Step05ActualFirstBareWilsonCapBorel432
import Step05ActualFirstVariableFreeEndCorrectorBorel432
import Step05ActualFirstHeldPhysicalPrimitiveBorel432
import B7ActualFirstVariableCorrectedHeldWick432

/-! Literal actual first corrected variable-m bank composition:
W compatible P0, X raw column and free/grouped transport, Ustar
coarse H, Vstar independent P1. This constructs measurable
per-label M0/Ep/Eh without changing the original raw law or
signed path shape. Fixed original wave and ζ (joint ζ corrector
and contour source separate). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
local notation "F" => SpinSite N
local notation "C" => SpinSite M
local notation "P" => SpinCompression N M
open ActualFirstHeldCountableColorPath432
variable (W X Vstar:Z→Paper.GaugeField N)(Ustar:Z→Paper.GaugeField M)
variable (hW:∀e,Measurable (fun z=>W z e))(hX:∀e,Measurable (fun z=>X z e))
variable (hVs:∀e,Measurable (fun z=>Vstar z e))(hUs:∀e,Measurable (fun z=>Ustar z e))
variable (z0:Z)(L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readW readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)

local notation "S" => actualFirstHeldVariableSmoothColumn432 X z0 L m cutF readX 1 a (M:=M)
local notation "P0" => actualFirstHeldBareProjection432 W cutF z0 readW 1 a
local notation "H" => actualFirstHeldVariableBandProjection432 Ustar z0 L hL m cutC η K readC L a
local notation "I0" => (const ActualCountableColorPath.one:HB Z F F Read)
local notation "A" => fun ζ=>actualFirstHeldVariableCorrector432 X z0 L m hL cutF readX a ζ (M:=M)

def actualFirstHeldCorrectedRawProduct432 (w ζ:ℂ):HB Z P P Read:=
  actualFirstHeldCompressionProduct432 S P0 I0 H w ζ (A ζ)

def actualFirstHeldCorrectedFlatProduct432 (ζ:ℂ):HB Z P P Read:=
  const ((actualFirstVariableCorrectedPairProduct L m hL
    (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a readW readX readC 0 ζ).flat)

theorem actualFirstHeldCorrectedRawProductBorel432 (w ζ:ℂ):
    (actualFirstHeldCorrectedRawProduct432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ).borel:=
  actualFirstHeldCompressionProductBorel432 S P0 I0 H w ζ (A ζ)
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a)
    (actualFirstHeldBareProjectionBorel432 W hW cutF z0 readW 1 a)
    (const_borel _) (actualFirstHeldVariableBandProjectionBorel432 Ustar hUs z0 L hL m cutC η K readC L a)
    (actualFirstHeldVariableCorrectorBorel432 X hX z0 L m hL cutF readX a ζ)

theorem actualFirstHeldCorrectedRawProductAt432 (w ζ:ℂ)(z:Z):
    (actualFirstHeldCorrectedRawProduct432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ).at z=
      (actualFirstVariableCorrectedPairProduct L m hL (W z) (X z) (Ustar z) cutF cutC η K a
        readW readX readC w ζ).raw:=by
  simp only [actualFirstHeldCorrectedRawProduct432,actualFirstHeldCompressionProductAt432,
    actualFirstHeldVariableSmoothColumnAt432,actualFirstHeldBareProjectionAt432,const_at,
    actualFirstHeldVariableBandProjectionAt432,actualFirstHeldVariableCorrectorAt432,
    actualFirstVariableCorrectedPairProduct,actualFirstVariableS,actualFirstColorP,actualFirstVariableH]

local notation "R" => fun w ζ=>actualFirstHeldCorrectedRawProduct432
  W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ
local notation "Rflat" => fun ζ=>actualFirstHeldCorrectedFlatProduct432
  L m hL cutF cutC η K a readW readX readC ζ

/-- Original exact raw/flat dependent shape. The numerical W/X/Us,
wave and ζ coefficients never enter these Path types. This is the
same Equiv.refl used in the actual B7 variable corrected pair. -/
def actualFirstHeldCorrectedShape432 (w ζ:ℂ)
    (i j:SpinCompression N M):
    (R w ζ).shape.Path i j≃(Rflat ζ).shape.Path i j:=
  Equiv.refl _

/-- Shape receipt is the original source shape:=Equiv.refl from
actualFirstVariableCorrectedPairProduct. No new finite numerical
path equivalence can be chosen in its place. -/
def actualFirstHeldCorrectedResidual432 (w ζ:ℂ)
    (eq:∀i j,(R w ζ).shape.Path i j≃(Rflat ζ).shape.Path i j):HB Z P P Read:=
  actualFirstHeldCompressionGroupedResidual432 X z0 readX a (R w ζ) (Rflat ζ) eq L

theorem actualFirstHeldCorrectedResidualBorel432 (w ζ:ℂ)
    (eq:∀i j,(R w ζ).shape.Path i j≃(Rflat ζ).shape.Path i j):
    (actualFirstHeldCorrectedResidual432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ eq).borel:=
  actualFirstHeldCompressionGroupedResidualBorel432 X z0 readX a (R w ζ) (Rflat ζ) eq L
    (actualFirstHeldCorrectedRawProductBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC η K a readW readX readC w ζ)
    (const_borel _) hX

def actualFirstHeldCorrectedResolvent432 (w ζ:ℂ)
    (eq:∀i j,(R w ζ).shape.Path i j≃(Rflat ζ).shape.Path i j):HB Z P P Read:=
  actualFirstHeldCompressionInverse432 (A ζ)
    (actualFirstHeldCorrectedResidual432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ eq)

theorem actualFirstHeldCorrectedResolventBorel432 (w ζ:ℂ)
    (eq:∀i j,(R w ζ).shape.Path i j≃(Rflat ζ).shape.Path i j):
    (actualFirstHeldCorrectedResolvent432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ eq).borel:=
  actualFirstHeldCompressionInverseBorel432 _ _
    (actualFirstHeldVariableCorrectorBorel432 X hX z0 L m hL cutF readX a ζ)
    (actualFirstHeldCorrectedResidualBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w ζ eq)

def actualFirstHeldCorrectedKT432 (w:ℂ)
    (eq:∀i j,(R w 0).shape.Path i j≃(Rflat 0).shape.Path i j):HB Z (F⊕C) P Read:=
  actualFirstHeldColorKT432 S P0 I0 H
    (actualFirstHeldCorrectedResolvent432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w 0 eq) w

theorem actualFirstHeldCorrectedKTBorel432 (w:ℂ)
    (eq:∀i j,(R w 0).shape.Path i j≃(Rflat 0).shape.Path i j):
    (actualFirstHeldCorrectedKT432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w eq).borel:=
  actualFirstHeldColorKTBorel432 S P0 I0 H _ w
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a)
    (actualFirstHeldBareProjectionBorel432 W hW cutF z0 readW 1 a)
    (const_borel _) (actualFirstHeldVariableBandProjectionBorel432 Ustar hUs z0 L hL m cutC η K readC L a)
    (actualFirstHeldCorrectedResolventBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w 0 eq)

def actualFirstHeldIndependentP1432:HB Z F F Read:=
  actualFirstHeldBareProjection432 Vstar cutF z0 readVs 1 a

theorem actualFirstHeldIndependentP1Borel432:
    (actualFirstHeldIndependentP1432 Vstar z0 cutF a readVs).borel:=
  actualFirstHeldBareProjectionBorel432 Vstar hVs cutF z0 readVs 1 a

/-- Fully specialized original fixed-wave measurable KT with its
own exact common path shape, rather than a supplied matching. -/
theorem actualFirstHeldCorrectedKTOriginalShapeBorel432 (w:ℂ):
    (actualFirstHeldCorrectedKT432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w
      (actualFirstHeldCorrectedShape432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w 0)).borel:=
  actualFirstHeldCorrectedKTBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
    η K a readW readX readC w _


/-- Original full shape including exact lifted geometry. -/
theorem actualFirstHeldCorrectedSameLift432 (w ζ:ℂ)(i j:SpinCompression N M)
    (p:(R w ζ).shape.Path i j):
    (R w ζ).shape.lift i j p=(Rflat ζ).shape.lift i j
      (actualFirstHeldCorrectedShape432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ i j p):=rfl

def actualFirstHeldOriginalCorrectedResidual432 (w ζ:ℂ):HB Z P P Read:=
  actualFirstHeldOriginalCompressionResidual432 X z0 readX a (R w ζ) (Rflat ζ)
    (actualFirstHeldCorrectedShape432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ)
    (actualFirstHeldCorrectedSameLift432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ) L

theorem actualFirstHeldOriginalCorrectedResidualBorel432 (w ζ:ℂ):
    (actualFirstHeldOriginalCorrectedResidual432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ).borel:=
  actualFirstHeldOriginalCompressionResidualBorel432 X z0 readX a _ _ _ _ L
    (actualFirstHeldCorrectedRawProductBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w ζ) (const_borel _) hX

theorem actualFirstHeldOriginalCorrectedResidualAt432 (w ζ:ℂ)(z:Z):
    (actualFirstHeldOriginalCorrectedResidual432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ).at z=
      actualFirstVariableCorrectedResidual L m hL (W z) (X z) (Ustar z) cutF cutC η K a
        readW readX readC w ζ:=by
  rw [actualFirstHeldOriginalCorrectedResidual432,actualFirstHeldOriginalCompressionResidualAt432]
  simp only [actualFirstHeldCorrectedRawProductAt432,actualFirstHeldCorrectedFlatProduct432,const_at]
  rfl

def actualFirstHeldOriginalCorrectedResolvent432 (w ζ:ℂ):HB Z P P Read:=
  actualFirstHeldCompressionInverse432 (A ζ)
    (actualFirstHeldOriginalCorrectedResidual432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ)

theorem actualFirstHeldOriginalCorrectedResolventBorel432 (w ζ:ℂ):
    (actualFirstHeldOriginalCorrectedResolvent432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ).borel:=
  actualFirstHeldCompressionInverseBorel432 _ _
    (actualFirstHeldVariableCorrectorBorel432 X hX z0 L m hL cutF readX a ζ)
    (actualFirstHeldOriginalCorrectedResidualBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w ζ)

theorem actualFirstHeldOriginalCorrectedResolventAt432 (w ζ:ℂ)(z:Z):
    (actualFirstHeldOriginalCorrectedResolvent432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w ζ).at z=
      actualFirstVariableCorrectedResolvent L m hL (W z) (X z) (Ustar z) cutF cutC
        η K a readW readX readC w ζ:=by
  simp only [actualFirstHeldOriginalCorrectedResolvent432,actualFirstHeldCompressionInverseAt432,
    actualFirstHeldVariableCorrectorAt432,actualFirstHeldOriginalCorrectedResidualAt432,
    actualFirstVariableCorrectedResolvent]

def actualFirstHeldOriginalCorrectedKT432 (w:ℂ):HB Z (F⊕C) P Read:=
  actualFirstHeldColorKT432 S P0 I0 H
    (actualFirstHeldOriginalCorrectedResolvent432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w 0) w

theorem actualFirstHeldOriginalCorrectedKTBorel432 (w:ℂ):
    (actualFirstHeldOriginalCorrectedKT432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).borel:=
  actualFirstHeldColorKTBorel432 S P0 I0 H _ w
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a)
    (actualFirstHeldBareProjectionBorel432 W hW cutF z0 readW 1 a)
    (const_borel _) (actualFirstHeldVariableBandProjectionBorel432 Ustar hUs z0 L hL m cutC η K readC L a)
    (actualFirstHeldOriginalCorrectedResolventBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w 0)

theorem actualFirstHeldOriginalCorrectedKTAt432 (w:ℂ)(z:Z):
    (actualFirstHeldOriginalCorrectedKT432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).at z=
      actualFirstVariableCorrectedKT L m hL (W z) (X z) (Ustar z) cutF cutC η K a readW readX readC w:=by
  simp only [actualFirstHeldOriginalCorrectedKT432,actualFirstHeldColorKTAt432,
    actualFirstHeldVariableSmoothColumnAt432,actualFirstHeldBareProjectionAt432,const_at,
    actualFirstHeldVariableBandProjectionAt432,actualFirstHeldOriginalCorrectedResolventAt432,
    actualFirstVariableCorrectedKT,actualFirstVariableS,actualFirstColorP,actualFirstVariableH]


local notation "KT" => fun w=>actualFirstHeldOriginalCorrectedKT432 W X Ustar z0 L m hL cutF cutC
  η K a readW readX readC w

def actualFirstHeldCorrectedM0432 (w:ℂ):HB Z F F Read:=
  actualFirstHeldColorInternal432 S I0 (KT w) w

theorem actualFirstHeldCorrectedM0Borel432 (w:ℂ):
    (actualFirstHeldCorrectedM0432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).borel:=
  actualFirstHeldColorInternalBorel432 S I0 (KT w) w
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a) (const_borel _)
    (actualFirstHeldOriginalCorrectedKTBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w)

theorem actualFirstHeldCorrectedM0At432 (w:ℂ)(z:Z):
    (actualFirstHeldCorrectedM0432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).at z=
      (actualFirstVariableCorrectedWickRaw L m hL (W z) (X z) (Ustar z) cutF cutC η K a
        readW readX readC w).M0:=by
  simp only [actualFirstHeldCorrectedM0432,actualFirstHeldColorInternalAt432,actualFirstHeldVariableSmoothColumnAt432,
    const_at,actualFirstHeldOriginalCorrectedKTAt432,actualFirstVariableCorrectedWickRaw,
    actualBuildPhysicalWickPrimitives,actualFirstVariableS]

def actualFirstHeldCorrectedRawEp432 (w:ℂ):HB Z C F Read:=actualFirstHeldColorParticleEnd432 S (KT w) w
def actualFirstHeldCorrectedRawEh432 (w:ℂ):HB Z F C Read:=actualFirstHeldColorHoleEnd432 S I0 H (KT w) w

theorem actualFirstHeldCorrectedRawEpAt432 (w:ℂ)(z:Z):
    (actualFirstHeldCorrectedRawEp432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).at z=
      (actualFirstVariableCorrectedWickRaw L m hL (W z) (X z) (Ustar z) cutF cutC η K a
        readW readX readC w).Ep:=by
  simp only [actualFirstHeldCorrectedRawEp432,actualFirstHeldColorParticleEndAt432,
    actualFirstHeldVariableSmoothColumnAt432,actualFirstHeldOriginalCorrectedKTAt432,
    actualFirstVariableCorrectedWickRaw,actualBuildPhysicalWickPrimitives,actualFirstVariableS]

theorem actualFirstHeldCorrectedRawEhAt432 (w:ℂ)(z:Z):
    (actualFirstHeldCorrectedRawEh432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).at z=
      (actualFirstVariableCorrectedWickRaw L m hL (W z) (X z) (Ustar z) cutF cutC η K a
        readW readX readC w).Eh:=by
  simp only [actualFirstHeldCorrectedRawEh432,actualFirstHeldColorHoleEndAt432,
    actualFirstHeldVariableSmoothColumnAt432,const_at,actualFirstHeldVariableBandProjectionAt432,
    actualFirstHeldOriginalCorrectedKTAt432,actualFirstVariableCorrectedWickRaw,
    actualBuildPhysicalWickPrimitives,actualFirstVariableS,actualFirstVariableH]

theorem actualFirstHeldCorrectedRawEpBorel432 (w:ℂ):
    (actualFirstHeldCorrectedRawEp432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).borel:=
  actualFirstHeldColorParticleEndBorel432 S (KT w) w
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a)
    (actualFirstHeldOriginalCorrectedKTBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w)

theorem actualFirstHeldCorrectedRawEhBorel432 (w:ℂ):
    (actualFirstHeldCorrectedRawEh432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).borel:=
  actualFirstHeldColorHoleEndBorel432 S I0 H (KT w) w
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a) (const_borel _)
    (actualFirstHeldVariableBandProjectionBorel432 Ustar hUs z0 L hL m cutC η K readC L a)
    (actualFirstHeldOriginalCorrectedKTBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w)

local notation "RawEp" => fun w=>actualFirstHeldCorrectedRawEp432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w
local notation "RawEh" => fun w=>actualFirstHeldCorrectedRawEh432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w
local notation "Flat" => actualFirstVariableCorrectedWickRaw L m hL (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a readW readX readC 0

def actualFirstHeldCorrectedSharpEp432(w:ℂ):HB Z C F Read:=
  add (actualFirstHeldVariableFreeParticleEnd432 X z0 L m hL cutF readX a)
    (actualFirstHeldGroupedEndDifference432 (RawEp w) (const Flat.Ep) (fun _ _=>Equiv.refl _)
      (fun i=>actualSmoothRoot L i.1) X z0 readX a)

def actualFirstHeldCorrectedSharpEh432(w:ℂ):HB Z F C Read:=
  add (actualFirstHeldVariableFreeHoleEnd432 X z0 L m hL cutF readX a)
    (actualFirstHeldGroupedEndDifference432 (RawEh w) (const Flat.Eh) (fun _ _=>Equiv.refl _)
      Prod.fst X z0 readX a)

theorem actualFirstHeldCorrectedSharpEpBorel432 (w:ℂ):
    (actualFirstHeldCorrectedSharpEp432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).borel:=
  add_borel _ _ (actualFirstHeldVariableFreeParticleEndBorel432 X hX z0 L m hL cutF readX a)
    (actualFirstHeldGroupedEndDifferenceBorel432 _ _ _ _ X z0 readX a
      (actualFirstHeldCorrectedRawEpBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
        η K a readW readX readC w) (const_borel _) hX)

theorem actualFirstHeldCorrectedSharpEhBorel432 (w:ℂ):
    (actualFirstHeldCorrectedSharpEh432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).borel:=
  add_borel _ _ (actualFirstHeldVariableFreeHoleEndBorel432 X hX z0 L m hL cutF readX a)
    (actualFirstHeldGroupedEndDifferenceBorel432 _ _ _ _ X z0 readX a
      (actualFirstHeldCorrectedRawEhBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
        η K a readW readX readC w) (const_borel _) hX)

theorem actualFirstHeldCorrectedSharpEpAt432(w:ℂ)(z:Z):
    (actualFirstHeldCorrectedSharpEp432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).at z=
      (actualFirstVariableCorrectedSharpWickDistinctP1 L m hL (W z) (X z) (Vstar z) (Ustar z)
        cutF cutC η K a readW readX readVs readC w).Ep:=by
  simp only [actualFirstHeldCorrectedSharpEp432,add_at,actualFirstHeldVariableFreeParticleEndAt432,
    actualFirstHeldGroupedEndDifferenceAt432,actualFirstHeldCorrectedRawEpAt432,const_at,
    actualFirstVariableCorrectedSharpWickDistinctP1]

theorem actualFirstHeldCorrectedSharpEhAt432(w:ℂ)(z:Z):
    (actualFirstHeldCorrectedSharpEh432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w).at z=
      (actualFirstVariableCorrectedSharpWickDistinctP1 L m hL (W z) (X z) (Vstar z) (Ustar z)
        cutF cutC η K a readW readX readVs readC w).Eh:=by
  simp only [actualFirstHeldCorrectedSharpEh432,add_at,actualFirstHeldVariableFreeHoleEndAt432,
    actualFirstHeldGroupedEndDifferenceAt432,actualFirstHeldCorrectedRawEhAt432,const_at,
    actualFirstVariableCorrectedSharpWickDistinctP1]


/-- Full original nine primitive families of the actual corrected
first sharp physical bank. Constant spin P± and J use original
realForm. M0 uses compatible W while P1 is independently Vstar. -/
structure ActualFirstHeldSharpPrimitiveBank432 where
  Pplus J Pminus P Pc M0 Mc:HB Z F F Read
  Ep:HB Z C F Read
  Eh:HB Z F C Read

def actualFirstHeldSharpPrimitiveBank432 (w:ℂ):ActualFirstHeldSharpPrimitiveBank432 (Z:=Z)(N:=N)(M:=M)(Read:=Read):=
  let P1:=actualFirstHeldIndependentP1432 Vstar z0 cutF a readVs
  let M0:=actualFirstHeldCorrectedM0432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w
  ⟨const actualColorPlusBlock,const actualColorJBlock,const actualColorMinusBlock,P1,
    actualFirstHeldComplement432 P1,M0,actualFirstHeldComplement432 M0,
    actualFirstHeldCorrectedSharpEp432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w,
    actualFirstHeldCorrectedSharpEh432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC w⟩

def ActualFirstHeldSharpPrimitiveBank432.at
    (A:ActualFirstHeldSharpPrimitiveBank432 (Z:=Z)(N:=N)(M:=M)(Read:=Read))(z:Z):
    ActualPhysicalWickPrimitiveBank N M Read:=
  ⟨A.Pplus.at z,A.J.at z,A.Pminus.at z,A.P.at z,A.Pc.at z,A.M0.at z,A.Mc.at z,A.Ep.at z,A.Eh.at z⟩

theorem actualFirstHeldSharpPrimitiveBankAt432 (w:ℂ)(z:Z):
    (actualFirstHeldSharpPrimitiveBank432 W X Vstar Ustar z0 L m hL cutF cutC η K a readW readX readVs readC w).at z=
      actualFirstVariableCorrectedSharpWickDistinctP1 L m hL (W z) (X z) (Vstar z) (Ustar z)
        cutF cutC η K a readW readX readVs readC w:=by
  simp only [actualFirstHeldSharpPrimitiveBank432,ActualFirstHeldSharpPrimitiveBank432.at,const_at,
    actualFirstHeldIndependentP1432,actualFirstHeldBareProjectionAt432,actualFirstHeldComplementAt432,
    actualFirstHeldCorrectedM0At432,actualFirstHeldCorrectedSharpEpAt432,actualFirstHeldCorrectedSharpEhAt432,
    actualFirstVariableCorrectedSharpWickDistinctP1,actualFirstVariableCorrectedWickRaw,
    actualBuildPhysicalWickPrimitives,actualFirstColorP]
  rfl

theorem actualFirstHeldSharpPrimitiveBankBorel432 (w:ℂ):
    let A:=actualFirstHeldSharpPrimitiveBank432 W X Vstar Ustar z0 L m hL cutF cutC η K a readW readX readVs readC w
    A.Pplus.borel ∧ A.J.borel ∧ A.Pminus.borel ∧ A.P.borel ∧ A.Pc.borel ∧
      A.M0.borel ∧ A.Mc.borel ∧ A.Ep.borel ∧ A.Eh.borel:=by
  intro A
  have hp:=actualFirstHeldIndependentP1Borel432 Vstar hVs z0 cutF a readVs
  have hm:=actualFirstHeldCorrectedM0Borel432 W X Ustar hW hX hUs z0 L m hL cutF cutC η K a
    readW readX readC w
  exact ⟨const_borel _,const_borel _,const_borel _,hp,actualFirstHeldComplementBorel432 _ hp,
    hm,actualFirstHeldComplementBorel432 _ hm,
    actualFirstHeldCorrectedSharpEpBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w,
    actualFirstHeldCorrectedSharpEhBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC w⟩


end
end Step17Source.Occupied.Marked
