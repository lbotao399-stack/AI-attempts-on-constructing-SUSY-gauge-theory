import ActualFirstTopPhysicalCRead432
import Step05ActualFirstTopDetSelectedScalarReentry432

/-! Direct physical top/determinant selected source. Zero-pivot
H cover priors are translated ONLY at the actual physical
pre-H key interpretation. The entire old chosen support and
new incident flag queries move together. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {Seed H Z:Type}[Fintype Seed][Fintype H]
variable (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))
variable (row:ActualOrdinaryRowConstants)(topMID:ActualFlagshipWilsonTopFamily432)
variable (U:Z→Paper.GaugeField (N*2))(βunit:ℂ)(t:ℝ)
local notation "K3" => ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel
local notation "K4" => ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel

/-- The original own support zero-pivot labels are already H
transformed. Translate to physical affine root with entire
footprint, not just the numerical record root. -/
variable (X3zero:K3→Finset(Paper.Lattice (N*2)))(X4zero:K4→Finset(Paper.Lattice (N*2)))
def actualFirstTopPhysicalSupport3_432(k:K3):Finset(Paper.Lattice (N*2)):=
  let a:=(actualFirstHardFineWilsonTopC3Bank432 N row topMID k).root
  let b:=(actualFirstHardFinePhysicalC3Bank432 N row topMID cutN k).root
  (X3zero k).image (fun v=>v+(b-a))
def actualFirstTopPhysicalSupport4_432(k:K4):Finset(Paper.Lattice (N*2)):=
  let a:=(actualFirstHardFineWilsonTopC4Bank432 N row topMID k).root
  let b:=(actualFirstHardFinePhysicalC4Bank432 N row topMID cutN k).root
  (X4zero k).image (fun v=>v+(b-a))

def actualFirstTopPhysicalRead3_432(k:K3):Finset(Paper.Lattice (N*2)×Fin 4):=
  actualTopPhysicalC3Reads432 (actualFirstHardFinePhysicalC3Bank432 N row topMID cutN k)
    (actualFirstTopPhysicalSupport3_432 N cutN row topMID X3zero k)
def actualFirstTopPhysicalRead4_432(k:K4):Finset(Paper.Lattice (N*2)×Fin 4):=
  actualTopPhysicalC4Reads432 (actualFirstHardFinePhysicalC4Bank432 N row topMID cutN k)
    (actualFirstTopPhysicalSupport4_432 N cutN row topMID X4zero k)

variable (eligible:Z→ActualFirstTopDetScalarKey432 N→Bool)
variable (guardHard:ActualFirstTopDetScalarKey432 N→Finset(Paper.Lattice (N*2)×Fin 4))
variable (regular:Finset (Paper.Lattice (N*2)×Fin 4))
variable (χ:Z→Paper.Lattice (N*2)×Fin 4→ℝ)
variable (requiredLocal:FineLink N→Bool)

/-- One actual optional branch, true original masks via
physical incident-face support. Here closed flag complement
matches definition D={chord>t}; original open good convention
is implemented off the equality boundary with the same reads.
No hard fine protector enters held determinant coefficients. -/
def actualFirstTopDetPhysicalSelectedScalar432(z:Z):ActualFirstTopDetScalarKey432 N→ℂ
  | .inl k=>by
    classical exact actualFirstHardFineTopC3ProtectedMayer432 N
      (actualFirstHardFinePhysicalC3Bank432 N row topMID cutN k) (U z) βunit
      (eligible z (.inl k) && decide (actualTopPhysicalGoodClosed432 (U z) t
        (actualFirstTopPhysicalSupport3_432 N cutN row topMID X3zero k)))
      ((actualFirstTopPhysicalRead3_432 N cutN row topMID X3zero k∪guardHard (.inl k))∩regular) (χ z)
  | .inr (.inl k)=>by
    classical exact actualFirstHardFineTopC4ProtectedMayer432 N
      (actualFirstHardFinePhysicalC4Bank432 N row topMID cutN k) (U z) βunit
      (eligible z (.inr (.inl k)) && decide (actualTopPhysicalGoodClosed432 (U z) t
        (actualFirstTopPhysicalSupport4_432 N cutN row topMID X4zero k)))
      ((actualFirstTopPhysicalRead4_432 N cutN row topMID X4zero k∪guardHard (.inr (.inl k)))∩regular) (χ z)
  | .inr (.inr k)=>
    if eligible z (.inr (.inr k)) && actualFirstDeterminantOptionalAllowed432 N requiredLocal k
      then actualFirstHeldDeterminantOptional432 N M L D z k else 0

end Step17Source.Occupied.Marked
