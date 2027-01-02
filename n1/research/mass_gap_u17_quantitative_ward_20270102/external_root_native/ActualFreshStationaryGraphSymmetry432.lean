import ActualFreshSignedPin432
import ActualOccupiedCountableCompressionColorBank432
import Mathlib.GroupTheory.Perm.Sign

/-! Fresh physical signed-H/spin path core extracted from the
literal tracked original consumers of the unavailable
ActualStationaryGraphHav432. This supplies the current explicit
graph candidate's signed spatial, reality and improper graph
pushes on the original path type; it does not reconstruct the
unavailable historical complete stationary incidence family.
No historical byte-identity or native replay claim. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section

abbrev ActualStationaryHChannel := Equiv.Perm (Fin 4) × (Fin 4→Bool)

variable {N:ℕ+}{Read:Type}

/-- Source coordinate i maps to h.1 i with its source sign
h.2 i, then the physical output translation t. -/
def actualStationaryHSpatial(h:ActualStationaryHChannel)
    (t x:Paper.Lattice N):Paper.Lattice N :=
  fun j=>t j+(if h.2 (h.1.symm j) then x (h.1.symm j)
    else -x (h.1.symm j))

def actualStationaryHSpatialInv(h:ActualStationaryHChannel)
    (t x:Paper.Lattice N):Paper.Lattice N :=
  fun i=>if h.2 i then x (h.1 i)-t (h.1 i)
    else -(x (h.1 i)-t (h.1 i))

theorem actualStationaryHSpatialInv_right(h:ActualStationaryHChannel)
    (t x:Paper.Lattice N):
    actualStationaryHSpatial h t (actualStationaryHSpatialInv h t x)=x:=by
  funext j
  by_cases hb:h.2 (h.1.symm j)
  · simp [actualStationaryHSpatial,actualStationaryHSpatialInv,hb,add_comm]
  · simp [actualStationaryHSpatial,actualStationaryHSpatialInv,hb,add_comm]

theorem actualStationaryHSpatialInv_left(h:ActualStationaryHChannel)
    (t x:Paper.Lattice N):
    actualStationaryHSpatialInv h t (actualStationaryHSpatial h t x)=x:=by
  funext i
  by_cases hb:h.2 i
  · simp [actualStationaryHSpatial,actualStationaryHSpatialInv,hb]
  · simp [actualStationaryHSpatial,actualStationaryHSpatialInv,hb]

/-- The negative branch reads the positive STORED predecessor
of the oriented image link. This is the exact original
extra minus-one in actualOldSignedPhysicalPulledCut432. -/
def actualStationaryHPositiveRead(h:ActualStationaryHChannel)
    (t:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    Paper.Lattice N×Fin 4 :=
  if h.2 e.2 then (actualStationaryHSpatial h t e.1,h.1 e.2)
  else (actualStationaryHSpatial h t e.1-Paper.unitStep (h.1 e.2),h.1 e.2)

def actualStationaryHPullField(h:ActualStationaryHChannel)
    (t:Paper.Lattice N)(U:Paper.GaugeField N):Paper.GaugeField N :=
  fun e=>if h.2 e.2 then U (actualStationaryHPositiveRead h t e)
    else (U (actualStationaryHPositiveRead h t e))⁻¹

/-- Actual integer cover displacement (not the periodic
nearest endpoint displacement). -/
def actualStationaryHLift(h:ActualStationaryHChannel)(d:LiftVector):LiftVector :=
  fun j=>if h.2 (h.1.symm j) then d (h.1.symm j)
    else -d (h.1.symm j)

def actualStationaryHImproper(h:ActualStationaryHChannel):Prop :=
  ((Equiv.Perm.sign h.1:ℤˣ):ℤ)*
    (∏ i:Fin 4,if h.2 i then (1:ℤ) else -1) = -1

/-- Explicit fresh physical Clifford conjugation from
the actual gamma matrices. A global phase of the original
spin lift is irrelevant in this endpoint conjugation. -/
def actualStationaryHPin(h:ActualStationaryHChannel):ActualFreshSpinMatrix432 :=
  actualFreshSignedPin432 h.1 h.2

theorem actualFreshStationaryHPinEntry432
    (h:ActualStationaryHChannel)(i j:Fin 4):
    ‖actualStationaryHPin h i j‖≤1 :=
  actualFreshSignedPinEntryBound432 h.1 h.2 i j

/-- EXACT labelled endpoint spin push as read by
ActualOldStationarySpinPositiveMass432 and
ActualOldStationaryDegreePathReadAgreement432.
A has already been generated on the pulled field and its
original positive stored read map, so do not pull its reads
a second time here. -/
def actualStationarySpinSpatialPush(h:ActualStationaryHChannel)
    (t:Paper.Lattice N)
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path i j:=Σ s:Fin 4,Σ u:Fin 4,
    A.Path (actualStationaryHSpatialInv h t i.1,s)
      (actualStationaryHSpatialInv h t j.1,u)
  coeff i j p:=(actualStationaryHPin h i.2 p.1*
      star (actualStationaryHPin h j.2 p.2.1)) •
    A.coeff (actualStationaryHSpatialInv h t i.1,p.1)
      (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2
  lift i j p:=actualStationaryHLift h
    (A.lift (actualStationaryHSpatialInv h t i.1,p.1)
      (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2)
  reads i j p:=A.reads (actualStationaryHSpatialInv h t i.1,p.1)
    (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2
  weight i j p:=A.weight (actualStationaryHSpatialInv h t i.1,p.1)
    (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2
  weight_nonneg i j p:=A.weight_nonneg _ _ p.2.2

/-- Literal antiunitary spin reality image. The true
Paper.realForm signed partner is used; color matrix
entries are conjugated at their fixed original endpoints.
The lift and read lists are unchanged. -/
def actualStationarySpinRealityImage
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path i j:=Σ s:Fin 4,Σ u:Fin 4,A.Path (i.1,s) (j.1,u)
  coeff i j p:=(Paper.realForm i.2 p.1*
      star (Paper.realForm j.2 p.2.1)) •
    (A.coeff (i.1,p.1) (j.1,p.2.1) p.2.2).map star
  lift i j p:=A.lift (i.1,p.1) (j.1,p.2.1) p.2.2
  reads i j p:=A.reads (i.1,p.1) (j.1,p.2.1) p.2.2
  weight i j p:=A.weight (i.1,p.1) (j.1,p.2.1) p.2.2
  weight_nonneg i j p:=A.weight_nonneg _ _ p.2.2

def actualStationarySpinRealityAverage
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  (A.add (actualStationarySpinRealityImage A)).scale (1/2:ℂ)

/-- Original graph action for improper signed channel uses
minus adjoint after actual reality projection. Do NOT use
this graph action for the original full symmetric band;
that band uses the direct spatial spin push with its own
orientation parity instead. -/
def actualStationaryGraphChannelPush(h:ActualStationaryHChannel)
    (t:Paper.Lattice N)
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read := by
  classical
  exact if actualStationaryHImproper h then
    actualStationarySpinSpatialPush h t
      ((actualStationarySpinRealityAverage A).adj.scale (-1))
  else actualStationarySpinSpatialPush h t (actualStationarySpinRealityAverage A)

end
end Step17Source.Occupied.Marked
