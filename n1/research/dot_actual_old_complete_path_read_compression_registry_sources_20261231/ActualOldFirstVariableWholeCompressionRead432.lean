import ActualOldFirstPrimitivePathRelation432
import ActualOldGroupedDifferenceReadAgreement432
import ActualRootContourPathReadAgreement432

/-! Same actual old first variable-order same-X physical raw Gram
and Neumann path relations. X and independent inherited Vs are
not identified. Fixed flat reference alignment belongs to the
literal same-shape actual chart, not a re-fit. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (L m:ℕ)(hL:0<L)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)

def actualOldFirstVariableRawProductAgreement432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualFirstVariablePairProduct L m hL X U cutF cutC η K a rX rC z ζ).raw
      (actualFirstVariablePairProduct L m hL X' U' cutF cutC η K a rX rC z ζ).raw agree:=
  let hs:=actualFirstVariableSmoothReadAgreement432 (M:=M) X X' cutF rX 1 a hx L m
  let hp:=actualOldBareColorProjectionReadAgreement432 X X' cutF rX 1 a hx
  let hh:=actualFirstVariableBandProjectionReadAgreement432 U U' cutC rC L a hu L m hL η K
  let hc:=actualFirstVariableCorrectorReadAgreement432 (M:=M) X X' cutF rX a hx L m hL ζ
  ((hs.gram hp (refl ActualCountableColorPath.one) hh z).add
    ((refl ActualCountableColorPath.one).scale (-ζ))).mul hc

/-- Exact actual raw/flat constructor, both reference arrays
identically the same flat coefficient; hflat identifies the
recursive congruence label with the literal first shape. It
is an equality on actual labels, not an analytic estimate. -/
def actualOldFirstVariableResidualAgreement432(z ζ:ℂ)
    (hflat:let F:=actualFirstVariablePairProduct L m hL X U cutF cutC η K a rX rC z ζ
      let F':=actualFirstVariablePairProduct L m hL X' U' cutF cutC η K a rX rC z ζ
      let h:=actualOldFirstVariableRawProductAgreement432 L m hL X X' U U' cutF cutC η K a rX rC hx hu z ζ
      ∀i j p,F.flat.coeff i j (F.shape i j p)=
        F'.flat.coeff i j (F'.shape i j (h.shape i j p))):
    ActualCountablePathReadAgreement432
      (actualFirstVariableResidual L m hL X U cutF cutC η K a rX rC z ζ)
      (actualFirstVariableResidual L m hL X' U' cutF cutC η K a rX rC z ζ) agree:=
  actualOldCompressionResidualReadAgreement432 _ _ L X X' rX a agree
    (actualOldFirstVariableRawProductAgreement432 L m hL X X' U U' cutF cutC η K a rX rC hx hu z ζ)
    hflat hx

def actualOldFirstVariableResolventAgreement432(z ζ:ℂ)
    (hE:ActualCountablePathReadAgreement432
      (actualFirstVariableResidual L m hL X U cutF cutC η K a rX rC z ζ)
      (actualFirstVariableResidual L m hL X' U' cutF cutC η K a rX rC z ζ) agree):
    ActualCountablePathReadAgreement432
      (actualFirstVariableResolvent L m hL X U cutF cutC η K a rX rC z ζ)
      (actualFirstVariableResolvent L m hL X' U' cutF cutC η K a rX rC z ζ) agree:=
  (actualFirstVariableCorrectorReadAgreement432 X X' cutF rX a hx L m hL ζ).mul
    (series (fun _=>1) (fun j=>hE.pow j))

def actualOldFirstVariableKTAgreement432(z:ℂ)
    (hZ:ActualCountablePathReadAgreement432
      (actualFirstVariableResolvent L m hL X U cutF cutC η K a rX rC z 0)
      (actualFirstVariableResolvent L m hL X' U' cutF cutC η K a rX rC z 0) agree):
    ActualCountablePathReadAgreement432
      (actualFirstVariableKT L m hL X U cutF cutC η K a rX rC z)
      (actualFirstVariableKT L m hL X' U' cutF cutC η K a rX rC z) agree:=
  (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx L m).KT
    (actualOldBareColorProjectionReadAgreement432 X X' cutF rX 1 a hx)
    (refl ActualCountableColorPath.one)
    (actualFirstVariableBandProjectionReadAgreement432 U U' cutC rC L a hu L m hL η K)
    hZ z

/-- Actual literal contour bank: ζ only changes actual numerical
free Fourier coefficient and shifted Gram constant. Its shape
and complete read list are definitional in the literal source. -/
def actualOldFirstVariableContourAgreement432(z:ℂ)
    (hz:∀ζ,ActualCountablePathReadAgreement432
      (actualFirstVariableResolvent L m hL X U cutF cutC η K a rX rC z ζ)
      (actualFirstVariableResolvent L m hL X' U' cutF cutC η K a rX rC z ζ) agree)
    (hshape:∀ζ i j p,(hz ζ).shape i j p=(hz 0).shape i j p):
    ActualRootContourReadAgreement432
      (actualFirstVariableContour L m hL X U cutF cutC η K a rX rC z)
      (actualFirstVariableContour L m hL X' U' cutF cutC η K a rX rC z) agree where
  atZero:=hz 0
  atValue:=hz
  transportA _ _ _ _:=rfl
  commute ζ i j p:=hshape ζ i j p

end
end Step17Source.Occupied.Marked
