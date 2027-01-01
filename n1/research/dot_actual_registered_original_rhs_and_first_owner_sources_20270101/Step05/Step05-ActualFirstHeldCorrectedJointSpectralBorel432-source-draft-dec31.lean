import Step05ActualFirstHeldCorrectedVariableWickBorel432
import Step05ActualFirstRootContourLogBorel432

/-! Actual original corrected Neumann bank with jointly varying ζ.
Its true shape/read/lift are independent of the numerical external
spectral parameter. The raw W/X/Us and zero-wave flat same-lift
expression use the SAME ζ. This is the original contour integrand. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
local notation "F" => SpinSite N
local notation "C" => SpinSite M
local notation "P" => SpinCompression N M
open ActualFirstHeldCountableColorPath432
variable (W X:Z→Paper.GaugeField N)(Ustar:Z→Paper.GaugeField M)
variable (hW:∀e,Measurable (fun z=>W z e))(hX:∀e,Measurable (fun z=>X z e))
variable (hUs:∀e,Measurable (fun z=>Ustar z e))
variable (z0:Z)(L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readW readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (ζ:Z→ℂ)(hζ:Measurable ζ)
variable (hGram:∀u v:ActualCellCompression L,Measurable (fun p:Z×(Fin 4→ℝ)=>
  actualFirstVariableCellGram L m hL (fun μ=>(p.2 μ:ℂ)) u v))
local notation "S" => actualFirstHeldVariableSmoothColumn432 X z0 L m cutF readX 1 a (M:=M)
local notation "P0" => actualFirstHeldBareProjection432 W cutF z0 readW 1 a
local notation "H" => actualFirstHeldVariableBandProjection432 Ustar z0 L hL m cutC η K readC L a
local notation "I0" => (const ActualCountableColorPath.one:HB Z F F Read)
local notation "A" => actualFirstHeldVariableJointCorrector432 X z0 L m hL cutF readX a ζ (M:=M)

def actualFirstHeldCorrectedJointProduct432 (w:ℂ):HB Z P P Read:=
  actualFirstHeldCompressionJointProduct432 S P0 I0 H w ζ z0 A

theorem actualFirstHeldCorrectedJointProductBorel432 (w:ℂ):
    (actualFirstHeldCorrectedJointProduct432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC ζ w).borel:=
  actualFirstHeldCompressionJointProductBorel432 S P0 I0 H w ζ z0 A hζ
    (actualFirstHeldVariableSmoothColumnBorel432 X hX z0 L m cutF readX 1 a)
    (actualFirstHeldBareProjectionBorel432 W hW cutF z0 readW 1 a) (const_borel _)
    (actualFirstHeldVariableBandProjectionBorel432 Ustar hUs z0 L hL m cutC η K readC L a)
    (actualFirstHeldVariableJointCorrectorBorel432 X hX z0 L m hL cutF readX a ζ hζ hGram)

theorem actualFirstHeldCorrectedJointProductAt432 (w:ℂ)(z:Z):
    (actualFirstHeldCorrectedJointProduct432 W X Ustar z0 L m hL cutF cutC η K a
      readW readX readC ζ w).at z=
      (actualFirstVariableCorrectedPairProduct L m hL (W z) (X z) (Ustar z) cutF cutC η K a
        readW readX readC w (ζ z)).raw:=by
  simp only [actualFirstHeldCorrectedJointProduct432,actualFirstHeldCompressionJointProductAt432,
    actualFirstHeldVariableSmoothColumnAt432,actualFirstHeldBareProjectionAt432,const_at,
    actualFirstHeldVariableBandProjectionAt432,actualFirstHeldVariableJointCorrectorAt432,
    actualFirstVariableCorrectedPairProduct,actualFirstVariableS,actualFirstColorP,actualFirstVariableH]

local notation "R" => fun w=>actualFirstHeldCorrectedJointProduct432 W X Ustar z0 L m hL cutF cutC
  η K a readW readX readC ζ w
local notation "Rflat" => actualFirstHeldCorrectedJointProduct432
  (fun _=>1) (fun _=>1) (fun _=>1) z0 L m hL cutF cutC η K a readW readX readC ζ 0

def actualFirstHeldCorrectedJointShape432 (w:ℂ)(i j:P):
    (R w).shape.Path i j≃Rflat.shape.Path i j:=Equiv.refl _

theorem actualFirstHeldCorrectedJointSameLift432 (w:ℂ)(i j:P)(p:(R w).shape.Path i j):
    (R w).shape.lift i j p=Rflat.shape.lift i j
      (actualFirstHeldCorrectedJointShape432 W X Ustar z0 L m hL cutF cutC η K a
        readW readX readC ζ w i j p):=rfl

def actualFirstHeldCorrectedJointResidual432 (w:ℂ):HB Z P P Read:=
  actualFirstHeldOriginalCompressionResidual432 X z0 readX a (R w) Rflat
    (actualFirstHeldCorrectedJointShape432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC ζ w)
    (actualFirstHeldCorrectedJointSameLift432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC ζ w) L

theorem actualFirstHeldCorrectedJointResidualBorel432 (w:ℂ):
    (actualFirstHeldCorrectedJointResidual432 W X Ustar z0 L m hL cutF cutC η K a
      readW readX readC ζ w).borel:=
  actualFirstHeldOriginalCompressionResidualBorel432 X z0 readX a _ _ _ _ L
    (actualFirstHeldCorrectedJointProductBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC ζ hζ hGram w)
    (actualFirstHeldCorrectedJointProductBorel432 (fun _=>1) (fun _=>1) (fun _=>1)
      (fun _=>measurable_const) (fun _=>measurable_const) (fun _=>measurable_const)
      z0 L m hL cutF cutC η K a readW readX readC ζ hζ hGram 0) hX

theorem actualFirstHeldCorrectedJointResidualAt432 (w:ℂ)(z:Z):
    (actualFirstHeldCorrectedJointResidual432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC ζ w).at z=
      actualFirstVariableCorrectedResidual L m hL (W z) (X z) (Ustar z) cutF cutC η K a
        readW readX readC w (ζ z):=by
  rw [actualFirstHeldCorrectedJointResidual432,actualFirstHeldOriginalCompressionResidualAt432]
  simp only [actualFirstHeldCorrectedJointProductAt432]
  rfl

def actualFirstHeldCorrectedJointResolvent432 (w:ℂ):HB Z P P Read:=
  actualFirstHeldCompressionInverse432 A
    (actualFirstHeldCorrectedJointResidual432 W X Ustar z0 L m hL cutF cutC η K a readW readX readC ζ w)

theorem actualFirstHeldCorrectedJointResolventBorel432 (w:ℂ):
    (actualFirstHeldCorrectedJointResolvent432 W X Ustar z0 L m hL cutF cutC η K a
      readW readX readC ζ w).borel:=
  actualFirstHeldCompressionInverseBorel432 _ _
    (actualFirstHeldVariableJointCorrectorBorel432 X hX z0 L m hL cutF readX a ζ hζ hGram)
    (actualFirstHeldCorrectedJointResidualBorel432 W X Ustar hW hX hUs z0 L m hL cutF cutC
      η K a readW readX readC ζ hζ hGram w)

theorem actualFirstHeldCorrectedJointResolventAt432 (w:ℂ)(z:Z):
    (actualFirstHeldCorrectedJointResolvent432 W X Ustar z0 L m hL cutF cutC η K a
      readW readX readC ζ w).at z=actualFirstVariableCorrectedResolvent L m hL (W z) (X z) (Ustar z)
        cutF cutC η K a readW readX readC w (ζ z):=by
  simp only [actualFirstHeldCorrectedJointResolvent432,actualFirstHeldCompressionInverseAt432,
    actualFirstHeldVariableJointCorrectorAt432,actualFirstHeldCorrectedJointResidualAt432,
    actualFirstVariableCorrectedResolvent]

end
end Step17Source.Occupied.Marked
