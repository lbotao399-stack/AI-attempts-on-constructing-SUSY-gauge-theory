import ActualOccupiedCellResolventPhysicalPath432
import ActualThreeListPhysicalWordProducer432

/-! Literal physical first/ordinary occupied compression at the
actual held arguments. P and H come from the actual corrected
band fields; S comes from the actual smooth auxiliary path source.
Column uses separately clipped raw tree gauge as selected in Integrand §1.
Stationary G rows are the previous actual chronological fit, not a
new independent projection. Complex wave analytic dual explicitly
does NOT conjugate the wave. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualReindexPhysicalField (A:Paper.FieldOp N):Matrix (Slot N) (Slot N) ℂ:=
  fun i j=>A ((slotEquiv N).symm i) ((slotEquiv N).symm j)

def actualFirstPhysicalOccupiedBand (Vf:Paper.GaugeField (N*2)):
    Matrix (Slot N) (Slot N) ℂ:=
  actualReindexPhysicalField ((1/2:ℂ) • ((1:Paper.FieldOp N)+actualBareGroupedSign Vf))

/-- Literal same first bare grouped Wilson sign, expressed on the
true MID link array after hard-two map and actual auxiliary repair.
This does not require any doubled raw fine clipping. -/
def actualBareMIDGroupedSignSource (Vf:Paper.GaugeField N):Paper.FieldOp N:=
  ((1/16:ℝ) • actualBareMIDH Vf) *
    (∑' j:ℕ,∑r:Fin actualBareSignBlockLength,
      YM.CF.SignScalar.c (j*actualBareSignBlockLength+r.val) •
        ((actualBareMIDCappedPower actualBareSignBlockLength Vf)^j *
          (actualBareMIDSlack Vf)^r.val))

theorem actualBareMIDGroupedSignSource_hard (U:Paper.GaugeField (N*2)):
    actualBareMIDGroupedSignSource (Paper.fermionLinks U)=actualBareGroupedSign U:=rfl

def actualFirstMIDOccupiedBand (Vf:Paper.GaugeField N):
    Matrix (Slot N) (Slot N) ℂ:=
  actualReindexPhysicalField ((1/2:ℂ) • ((1:Paper.FieldOp N)+actualBareMIDGroupedSignSource Vf))

def actualOrdinaryPhysicalOccupiedBand (W:ℕ)(hW:0<W)(Vf:Paper.GaugeField N)
    (cut:Paper.Lattice N)(η K:ℝ):Matrix (Slot N) (Slot N) ℂ:=
  actualReindexPhysicalField (actualOccupiedBandExtension W hW .smooth Vf cut η K)

def actualFirstPhysicalSmoothColumn (L:ℕ)(Vf:Paper.GaugeField (N*2))
    (cut:Paper.Lattice N):Matrix (Slot N) (Slot M) ℂ:=
  signed (actualAuthorColumnPaths (actualSmoothFirstColumnPaths L Vf cut 0))

def actualOrdinaryPhysicalSmoothColumn (L:ℕ)(Vf:Paper.GaugeField N)
    (cut:Paper.Lattice N):Matrix (Slot N) (Slot M) ℂ:=
  signed (actualAuthorColumnPaths (actualSmoothMIDColumnPaths L Vf cut 0))

/-- Actual stationary graph lies in complementary/occupied ranges.
The G coefficient itself comes from the previous stationary
curvature-row recurrence; this definition does not fit it again. -/
def actualPhysicalStationaryGraph (G P:Matrix (Slot N) (Slot N) ℂ):
    Matrix (Slot N) (Slot N) ℂ:=(1-P)*G*P

structure ActualPhysicalCompressedChart (N M:ℕ+) where
  Sdag:Matrix (Slot N) (Slot M) ℂ
  P:Matrix (Slot N) (Slot N) ℂ
  H:Matrix (Slot M) (Slot M) ℂ
  Cin:Matrix (Slot N) (Slot N) ℂ
  Cout:Matrix (Slot M) (Slot M) ℂ

/-- First physical chart uses actual hard-two input sign, separately clipped raw
column links and clipped reference band links, distinct actual Ustar. Fine stationary
G_N=0 exactly; only outgoing actual fitted G is supplied. -/
def actualFirstPhysicalCompressionChart (L:ℕ)(hL:0<L)
    (Vf Vcolumn:Paper.GaugeField (N*2))(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K:ℝ)
    (Gout:Matrix (Slot M) (Slot M) ℂ):ActualPhysicalCompressedChart N M:=
  let P:=actualFirstPhysicalOccupiedBand Vf
  let H:=actualOrdinaryPhysicalOccupiedBand L hL Ustar cutC η K
  ⟨actualFirstPhysicalSmoothColumn L Vcolumn cutF,P,H,0,actualPhysicalStationaryGraph Gout H⟩

/-- Actual first compound chart: the hard-two map first produces
the MID field. Repair/clipping for occupied transfer acts on that
MID/coarse pair, not on a new independently sampled fine field.
Raw source marks still read the entire original physical fine U. -/
def actualFirstMIDCompressionChart (L:ℕ)(hL:0<L)
    (Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K:ℝ)
    (Gout:Matrix (Slot M) (Slot M) ℂ):ActualPhysicalCompressedChart N M:=
  let P:=actualFirstMIDOccupiedBand Vf
  let H:=actualOrdinaryPhysicalOccupiedBand L hL Ustar cutC η K
  ⟨actualOrdinaryPhysicalSmoothColumn L Vcolumn cutF,P,H,0,actualPhysicalStationaryGraph Gout H⟩

def actualOrdinaryPhysicalCompressionChart (W L:ℕ)(hW:0<W)(hL:0<L)
    (Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K:ℝ)
    (Gin:Matrix (Slot N) (Slot N) ℂ)(Gout:Matrix (Slot M) (Slot M) ℂ):
    ActualPhysicalCompressedChart N M:=
  let P:=actualOrdinaryPhysicalOccupiedBand W hW Vf cutF η K
  let H:=actualOrdinaryPhysicalOccupiedBand (L*W) (Nat.mul_pos hL hW) Ustar cutC η K
  ⟨actualOrdinaryPhysicalSmoothColumn L Vcolumn cutF,P,H,
    actualPhysicalStationaryGraph Gin P,actualPhysicalStationaryGraph Gout H⟩

namespace ActualPhysicalCompressedChart
variable (A:ActualPhysicalCompressedChart N M)
def B:Matrix (Slot N) (Slot N) ℂ:=1+A.Cin
def AF (z:ℂ):Matrix (ActualCompressionCodomain N M) (Slot N) ℂ:=
  actualPhysicalAF A.Sdag z
def AG (z:ℂ):Matrix (ActualCompressionCodomain N M) (Slot M) ℂ:=
  actualPhysicalAG A.Sdag z
def R (z:ℂ):Matrix (ActualCompressionCodomain N M) (Slot N⊕Slot M) ℂ:=
  Matrix.fromCols (A.AF z*A.B) (A.AG z)
def Pcal:Matrix (Slot N⊕Slot M) (Slot N⊕Slot M) ℂ:=
  Matrix.fromBlocks A.P 0 0 (1-A.H)

/-- Analytic continuation of the real Gram: Rsharp(z)=R(conj z)†.
Thus scalar complex wave in the actual row is z, never conjugated.
At z real this is the true positive compressed Gram. -/
def Gram (z:ℂ):Matrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M) ℂ:=
  A.R z*A.Pcal*(A.R (star z))ᴴ

def Inverse (z:ℂ):Matrix (ActualCompressionCodomain N M) (ActualCompressionCodomain N M) ℂ:=(A.Gram z)⁻¹

/-- One common inverse, direct analytic row continuation. -/
def KT (z:ℂ):Matrix (Slot N⊕Slot M) (ActualCompressionCodomain N M) ℂ:=
  A.Pcal*(A.R (star z))ᴴ*A.Inverse z
def Krow (z:ℂ):Matrix (Slot N) (ActualCompressionCodomain N M) ℂ:=
  fun i j=>A.KT z (.inl i) j
def Trow (z:ℂ):Matrix (Slot M) (ActualCompressionCodomain N M) ℂ:=
  fun i j=>A.KT z (.inr i) j
def internal (z:ℂ):Matrix (Slot N) (Slot N) ℂ:=A.B*A.Krow z*A.AF z
def Ep (z:ℂ):Matrix (Slot M) (Slot N) ℂ:=A.Trow z*A.AF z
def Eh (z:ℂ):Matrix (Slot N) (Slot M) ℂ:=A.B*A.Krow z*A.AG z*A.H
def graph (z:ℂ):Matrix (Slot M) (Slot M) ℂ:=-(A.Trow z*A.AG z*A.H)-A.Cout

/-- Actual rooted half log Gram via right-half-plane contour.
At z real compatible, determinant is positive in paired orientation;
complex continuation is analytic from zero wave. No cyclic trace
used to extract a single root. m,M are actual gap bounds. -/
def logRoot (z:ℂ)(m M0:ℝ)(i:ActualCompressionCodomain N M):ℂ:=
  (1/2:ℂ)*∫ t in (0:ℝ)..1,
    let phase:=Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))
    let ζ:=(((m+M0)/2:ℝ):ℂ)+((M0/2:ℝ):ℂ)*phase
    Complex.log ζ*(((ζ • (1:Matrix (ActualCompressionCodomain N M)
      (ActualCompressionCodomain N M) ℂ)-A.Gram z)⁻¹) i i)*
      ((M0/2:ℝ):ℂ)*phase

def logCompression (z:ℂ)(m M0:ℝ):ℂ:=∑i,A.logRoot z m M0 i

theorem gramZero_real:
    A.Gram 0=A.R 0*A.Pcal*(A.R 0)ᴴ:=by simp [Gram]

theorem inverse_exact (z:ℂ)(h:IsUnit (A.Gram z)):
    A.Gram z*A.Inverse z=1:=by
  unfold Inverse
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

end ActualPhysicalCompressedChart
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualPhysicalCompressedChart.inverse_exact
