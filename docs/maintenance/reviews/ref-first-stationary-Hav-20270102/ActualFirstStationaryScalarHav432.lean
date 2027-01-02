import ActualFirstStationaryPhysicalHav432

/-! Original scalar R measured pair color-reality and true
H/translation normalization. Scalar closed root has no spin
Pin or AP restoration; original root-slot assignment retained
as an explicit existing source receipt, not a new chosen slot. -/
noncomputable section
namespace Step17Source.Occupied.Marked.StationaryHav
open XuGap.ActualStationarySignedAxialIncidence432
open scoped BigOperators Matrix
variable {N:ℕ+}

/-- Measured scalar B has two actual ordered argument-color
slots; real projection (B+bar B)/2 then normalized color. -/
def physicalScalarColorReality(B:ColorTensor 2):ColorTensor 2:=
  firstColorProject2 (fun u=>(B u+conj (B u))/2)

def physicalScalarPairValue(U:Paper.GaugeField N)(root:Paper.Lattice N)
    (hits:Fin 2→FirstStationaryBasedHit432)(B:ColorTensor 2):ℂ:=
  ∑c:Fin 2→Fin 3,physicalScalarColorReality B c*
    ∏q:Fin 2,firstStationaryBasedPaper432 N U root (hits q) (c q)

/-- One actual H-translated scalar source occurrence. The
physical output root in the original diagonal root-slot
record is physicalSpatial h t root. No division by a
spin/target count, no second color average. -/
def physicalScalarHValue(U:Paper.GaugeField N)(h:SignedChannel)
    (t root:Paper.Lattice N)(hits:Fin 2→FirstStationaryBasedHit432)
    (B:ColorTensor 2):ℂ:=
  (1/((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card SignedChannel:ℂ)))*
    physicalScalarPairValue (physicalPullback h t U) root hits B

def physicalScalarHReads {Read:Type}(h:SignedChannel)(t root:Paper.Lattice N)
    (hits:Fin 2→FirstStationaryBasedHit432)
    (r:(Paper.Lattice N×Fin 4)→List Read):List Read:=
  ((List.ofFn fun q:Fin 2=>actualOccupiedPaperReadList root
    (firstStationaryBasedLoop432 N.val (hits q))).flatten).flatMap
      (r∘physicalPositiveRead h t)

end Step17Source.Occupied.Marked.StationaryHav
