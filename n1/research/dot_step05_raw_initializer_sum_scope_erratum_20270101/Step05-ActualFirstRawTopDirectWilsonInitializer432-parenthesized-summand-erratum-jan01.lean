import Step05ActualRawTopDirectPhysicalTaylor432
import Step05ActualFirstRawTopWilsonC3C4Initializer432
import ActualPhysicalRowMatrixRegistration432
import Step05ActualFirstHeldSignedFineNativeMeasurable432

/-! Alternate direct physical RAW2N initializer input, not
an assertion of equality to missing old F1/F2/F3 functions.
Uses actual hard fine ell Fourier coefficient, true native
canonical lift at each leaf, one actual 384-channel average,
then actual Wilson residual degrees3/4. The coupled lift
producer consumes the corresponding actual cover polarized
coefficient, with actual convergence and lift receipts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCurvatureChord851
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def actualRawTopDirectF432(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:HistTwo)(k:ℕ)(a:Fin 3):ℝ:=
  rawTopPhysicalFaceCoeff432 A x (orderedFaceAxis p 0) (orderedFaceAxis p 1) k a

def actualRawTopDirectEll432(c:ActualHardRowConstants)(A:RawTopPhysicalPotential432 n)
    (x:Site n)(p:HistTwo)(k:ℕ)(a:Fin 3):ℝ:=
  ∑' z:LiftVector,∑ q:HistTwo,
    actualPhysicalFourierCoefficient (restrictActualRealMomentum
      (actualHardFineEllPhysical c)) z p q*
      rawTopPhysicalCovFaceCoeff432 A x (canonicalRoute z)
        (orderedFaceAxis q 0) (orderedFaceAxis q 1) k a

def actualRawTopDirectWilsonC3_432(A:RawTopPhysicalPotential432 n):ℝ:=
  ∑x:Site n,∑ p:HistTwo,∑ a:Fin 3,
    actualRawTopDirectF432 A x p 1 a*actualRawTopDirectF432 A x p 2 a

def actualRawTopDirectWilsonC4_432(A:RawTopPhysicalPotential432 n):ℝ:=
  ∑x:Site n,∑ p:HistTwo,
    ((∑ a:Fin 3,(actualRawTopDirectF432 A x p 1 a*actualRawTopDirectF432 A x p 3 a+
      (1/2:ℝ)*(actualRawTopDirectF432 A x p 2 a)^2))+
    (1/8:ℝ)*(∑ a:Fin 3,(actualRawTopDirectF432 A x p 1 a)^2)^2)

def actualRawTopDirectBaseC3_432(c:ActualHardRowConstants)(A:RawTopPhysicalPotential432 n):ℝ:=
  c.cdfine*actualRawTopDirectWilsonC3_432 A+
    ∑x:Site n,∑ p:HistTwo,∑ a:Fin 3,
      actualRawTopDirectEll432 c A x p 1 a*actualRawTopDirectEll432 c A x p 2 a

def actualRawTopDirectBaseC4_432(c:ActualHardRowConstants)(A:RawTopPhysicalPotential432 n):ℝ:=
  c.cdfine*actualRawTopDirectWilsonC4_432 A+
    ∑x:Site n,∑ p:HistTwo,∑ a:Fin 3,
      (actualRawTopDirectEll432 c A x p 1 a*actualRawTopDirectEll432 c A x p 3 a+
        (1/2:ℝ)*(actualRawTopDirectEll432 c A x p 2 a)^2)

/-- Actual original first physical signed pull of the potential,
with actual raw positive stored predecessor and sign. At the
raw top reference I there is no background adjoint factor. -/
variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualRawTopDirectSignedPotential432
    (cut:Paper.Lattice(N*2))(center:Paper.Lattice N)
    (A:RawTopPhysicalPotential432 (N*2).val)(h:ActualFirstSignedChannel432):
    RawTopPhysicalPotential432 (N*2).val:=
  fun e a=>(if h.2 e.2 then 1 else -1)*
    A (actualFirstSignedFineNativeStored432 N cut center h e) a

def actualRawTopDirectResidualC3_432(c:ActualHardRowConstants)
    (cut:Paper.Lattice(N*2))(center:Paper.Lattice N)
    (A:RawTopPhysicalPotential432 (N*2).val):ℝ:=
  actualRawTopDirectWilsonC3_432 A-
    (∑h:ActualFirstSignedChannel432,actualRawTopDirectBaseC3_432 c
      (actualRawTopDirectSignedPotential432 N cut center A h))/384

/-- Exact fresh C3 physical fourth coefficient on its original
numbered transported records. The record already contains its
original signed channel coefficient, never average again. -/
def actualRawTopDirectFreshC3Quartic432
    (cut:Paper.Lattice(N*2))(A:RawTopPhysicalPotential432 (N*2).val)
    (new3:ActualFlagshipC3LiftedBank432):ℝ:=
  ∑' p:ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel,
    ∑ c:Fin 3→Fin 3,
    let r:=actualClassicalC3NextPrior432 (M:=N*2) new3 p
    let S:=fun j:Fin 3=>fun k:ℕ=>
      rawTopPhysicalCovFaceCoeff432 A ((siteEquiv (N*2) cut).symm r.root)
        (r.route j) (r.plane j).val.1 (r.plane j).val.2 k (c j)
    (r.coeff*r.tint c)*(S 0 2*S 1 1*S 2 1+S 0 1*S 1 2*S 2 1+S 0 1*S 1 1*S 2 2)

def actualRawTopDirectResidualC4_432(c:ActualHardRowConstants)
    (cut:Paper.Lattice(N*2))(center:Paper.Lattice N)
    (A:RawTopPhysicalPotential432 (N*2).val)
    (new3:ActualFlagshipC3LiftedBank432):ℝ:=
  actualRawTopDirectWilsonC4_432 A-
    (∑h:ActualFirstSignedChannel432,actualRawTopDirectBaseC4_432 c
      (actualRawTopDirectSignedPotential432 N cut center A h))/384-
    actualRawTopDirectFreshC3Quartic432 N cut A new3

end Step17Source.Occupied.Marked
