import ActualOccupiedCountableCompressionColorBank432
import OriginalActualCompressionInversePath851

/-! Actual compression corrector source using the literal free cell
Gram resolvent on the physical spin/site codomain. The residual is
one paired raw-minus-flat group at its true lifted displacement and
full colour block, never separate absolute path sums. Full free
convolution produces identity only AFTER countable regrouping.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

def actualSpinCompressionCellIndex (L:ℕ)(hL:0<L)(i:SpinCompression N M):
    ActualCellCompression L:=
  match i with
  | .inl f=>.inl ⟨(fun μ=>⟨(f.val.1 μ).val%L,Nat.mod_lt _ hL⟩,f.val.2),f.property⟩
  | .inr g=>.inr ⟨g.val.2,g.property⟩

def actualSpinCompressionFineSite (L:ℕ)(i:SpinCompression N M):Paper.Lattice N:=
  match i with
  | .inl f=>f.val.1
  | .inr g=>actualSmoothRoot L g.val.1

def actualSpinCompressionOffset (L:ℕ)(hL:0<L)(i:SpinCompression N M):LiftVector:=
  match actualSpinCompressionCellIndex L hL i with
  | .inl f=>actualCellCentered L f.val.1
  | .inr _=>0

def actualSpinCompressionLift (L:ℕ)(hL:0<L)(i j:SpinCompression N M)(z:LiftVector):LiftVector:=
  fun μ=>(L:ℤ)*z μ+actualSpinCompressionOffset L hL j μ-
    actualSpinCompressionOffset L hL i μ

/-- Actual full reference Fourier path for the true contour inverse.
This is the same free resolvent as (Curved 5). The path color matrix
is kept whole and the corrector is evaluated on the compatible
column field. -/
def actualSpinCompressionCorrectorBank (W L:ℕ)(hW:0<W)(hL:0<L)
    (ζ:ℂ)(Vf:Paper.GaugeField N)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read where
  Path _ _:=LiftVector
  coeff i j z:=
    let route:=canonicalRoute (actualSpinCompressionLift L hL i j z)
    if actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite L i) route=
        actualSpinCompressionFineSite L j then
      (actualCellResolventFourier W L hW hL ζ z
        (actualSpinCompressionCellIndex L hL i) (actualSpinCompressionCellIndex L hL j)*
        actualOccupiedPaperAP cut (actualSpinCompressionFineSite L i) route) •
      Paper.adjoint (actualOccupiedPaperTransport Vf
        (actualSpinCompressionFineSite L i) route)
    else 0
  lift:=actualSpinCompressionLift L hL
  reads i j z:=(actualOccupiedPaperReadList (actualSpinCompressionFineSite L i)
    (canonicalRoute (actualSpinCompressionLift L hL i j z))).flatMap readMap
  weight i j z:=Real.exp (a*(canonicalRoute (actualSpinCompressionLift L hL i j z)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

/-- Equal formal path shape when evaluating the actual physical
expression at the actual links and at identity. The flat expression
must have the same literal exponent, lift and path labels; prior
stationary curvature rows evaluate zero there without removing their
keys. Not a replacement approximate inverse matrix. -/
structure ActualCompressionRawFlatPaths (I:Type) where
  raw flat:ActualCountableColorPath I I Read
  shape:∀i j,raw.Path i j≃flat.Path i j
  sameLift:∀i j p,raw.lift i j p=flat.lift i j (shape i j p)

/-- Original 1−(Z−ζ)A path residual. On each literal product path
subtract the ACTUAL flat block transported on the same lifted
endpoint before absolute. AP sign already in both coefficients;
do NOT impose a second AP sign on the transport below. -/
def actualCompressionGroupedResidual
    (F:ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M))
    (L:ℕ)(Vf:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read where
  Path:=F.raw.Path
  coeff i j p:=
    let route:=canonicalRoute (F.raw.lift i j p)
    F.flat.coeff i j (F.shape i j p)*
      Paper.adjoint (actualOccupiedPaperTransport Vf
        (actualSpinCompressionFineSite L i) route)-F.raw.coeff i j p
  lift:=F.raw.lift
  reads i j p:=F.raw.reads i j p++(actualOccupiedPaperReadList
    (actualSpinCompressionFineSite L i) (canonicalRoute (F.raw.lift i j p))).flatMap readMap
  weight i j p:=F.raw.weight i j p*
    Real.exp (a*(canonicalRoute (F.raw.lift i j p)).length)
  weight_nonneg i j p:=mul_nonneg (F.raw.weight_nonneg i j p) (Real.exp_pos _).le

/-- Actual raw Gram×corrector expression: the flat subtraction above
is applied to this literal full path bank, after all intermediate
color blocks have been contracted. -/
def actualCompressionProductBank
    (S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read)
    (P B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (z ζ:ℂ)(A:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  ((actualColorGram S P B H z).add
    (ActualCountableColorPath.one.scale (-ζ))).mul A

/-- Exact countable corrected inverse path expression for (Z−ζ)^-1.
Its term m includes m true grouped residual copies with original
lifted paths, not a scalar power of the absolute signed matrix. -/
def actualCompressionCountableInverse
    (A E:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read):
    ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read:=
  ActualCountableColorPath.mul A (ActualCountableColorPath.series (fun _=>1)
    (ActualCountableColorPath.pow E))

/-- The actual Neumann fixed matrix identity. This algebraic identity
does NOT assert a row path norm for an arbitrary residual; that
bound is supplied by original grouped free covariance estimate.
On complete actual raw/flat path expansion E=I−(Z−ζ)A is verified
by the full Fourier convolution, never by a truncated inverse. -/
theorem actualCompressionInverseFromSeries {I:Type}[Fintype I][DecidableEq I]
    (Z A E S:Matrix I I ℂ)(ζ:ℂ)
    (hZ:IsUnit (Z-ζ • 1))(hE:E=1-(Z-ζ • 1)*A)
    (hS:(1-E)*S=1):
    A*S=(Z-ζ • 1)⁻¹:=by
  have hz:(Z-ζ • 1)*(A*S)=1:=by
    rw [←Matrix.mul_assoc,show (Z-ζ • 1)*A=1-E by rw [hE]; abel]
    exact hS
  have hi:(Z-ζ • 1)⁻¹*(Z-ζ • 1)=1:=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ)
  calc
    A*S=((Z-ζ • 1)⁻¹*(Z-ζ • 1))*(A*S):=by rw [hi,one_mul]
    _=(Z-ζ • 1)⁻¹:=by rw [Matrix.mul_assoc,hz,mul_one]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCompressionInverseFromSeries
