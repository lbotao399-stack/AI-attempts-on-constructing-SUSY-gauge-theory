import ActualFirstStationaryPhysicalPin432
import ActualFirstStationaryColorProjection432
import ActualFirstStationaryGraphLiftDecode432

/-! Direct counterpart of original stationary graph H-average:
normalized spin reality, improper -adj, true physical
translation and signed path lifts, one final AP. Each original
intermediate path remains a numbered label. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.StationaryHav
open ActualCountableColorPath
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N:ℕ+}{Read:Type}
local notation "S" => SpinSite N
variable (A:ActualCountableColorPath S S Read)

def physicalSpinRealityImage:ActualCountableColorPath S S Read where
  Path i j:=Σs:Fin 4,Σu:Fin 4,A.Path (i.1,s) (j.1,u)
  coeff i j p:=(Paper.realForm i.2 p.1 * conj (Paper.realForm j.2 p.2.1)) •
    (A.coeff (i.1,p.1) (j.1,p.2.1) p.2.2).map star
  lift i j p:=A.lift (i.1,p.1) (j.1,p.2.1) p.2.2
  reads i j p:=A.reads (i.1,p.1) (j.1,p.2.1) p.2.2
  weight i j p:=A.weight (i.1,p.1) (j.1,p.2.1) p.2.2
  weight_nonneg i j p:=A.weight_nonneg (i.1,p.1) (j.1,p.2.1) p.2.2

def physicalSpinReality:ActualCountableColorPath S S Read:=
  (A.add (physicalSpinRealityImage A)).scale (1/2:ℂ)

variable (h:SignedChannel)(t:Paper.Lattice N)
local notation "inv" => physicalSpatialInv h t
local notation "R" => pinSigned h

def physicalSpinSpatialPush:ActualCountableColorPath S S Read where
  Path i j:=Σs:Fin 4,Σu:Fin 4,A.Path (inv i.1,s) (inv j.1,u)
  coeff i j p:=(R i.2 p.1*conj (R j.2 p.2.1)) •
    A.coeff (inv i.1,p.1) (inv j.1,p.2.1) p.2.2
  lift i j p:=physicalLift h (A.lift (inv i.1,p.1) (inv j.1,p.2.1) p.2.2)
  reads i j p:=A.reads (inv i.1,p.1) (inv j.1,p.2.1) p.2.2
  weight i j p:=A.weight (inv i.1,p.1) (inv j.1,p.2.1) p.2.2
  weight_nonneg i j p:=A.weight_nonneg (inv i.1,p.1) (inv j.1,p.2.1) p.2.2

def physicalGraphChannelPush:ActualCountableColorPath S S Read:=
  physicalSpinSpatialPush
    (if improper h then (physicalSpinReality A).adj.scale (-1) else physicalSpinReality A) h t

/-- Same transformed physical integer lift. Original path
stride divisor is exact on actual stationary measured keys;
use the actual physical cut, not sign from old input root.
No shortest representative of modulo endpoint is taken. -/
def physicalRestoreAP (cut:Paper.Lattice N)(stride:ℕ):ActualCountableColorPath S S Read where
  Path:=A.Path
  coeff i j p:=actualOccupiedPaperAP cut i.1
    (canonicalRoute (fun μ=>A.lift i j p μ/(stride:ℤ))) • A.coeff i j p
  lift:=A.lift
  reads:=A.reads
  weight:=A.weight
  weight_nonneg:=A.weight_nonneg

/-- The actual periodic measured tensor builder must use
physicalPullback h t U, and readMap∘physicalPositiveRead h t
before this push. The explicit callback is a physical builder
not a new fit; exact grouped measured tensor is frozen. -/
def physicalAveragedGraph
    (build:SignedChannel→Paper.Lattice N→ActualCountableColorPath S S Read)
    (cut:Paper.Lattice N)(stride:ℕ):ActualCountableColorPath S S Read where
  Path i j:=Σt:Paper.Lattice N,Σh:SignedChannel,
    (physicalGraphChannelPush (build h t) h t).Path i j
  coeff i j p:=(1/((Fintype.card (Paper.Lattice N):ℂ)*
    (Fintype.card SignedChannel:ℂ))) •
    (physicalRestoreAP (physicalGraphChannelPush (build p.2.1 p.1) p.2.1 p.1) cut stride).coeff i j p.2.2
  lift i j p:=(physicalGraphChannelPush (build p.2.1 p.1) p.2.1 p.1).lift i j p.2.2
  reads i j p:=(physicalGraphChannelPush (build p.2.1 p.1) p.2.1 p.1).reads i j p.2.2
  weight i j p:=(physicalGraphChannelPush (build p.2.1 p.1) p.2.1 p.1).weight i j p.2.2
  weight_nonneg i j p:=(physicalGraphChannelPush (build p.2.1 p.1) p.2.1 p.1).weight_nonneg i j p.2.2

end Step17Source.Occupied.Marked.StationaryHav
