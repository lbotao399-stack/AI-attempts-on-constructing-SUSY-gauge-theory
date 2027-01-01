import ActualFirstHardFineWilsonTopNumericalRole432
import ActualFirstHeldDeterminantRole432
import Mathlib.Tactic

/-! Exact first optional scalar sub-bank, restricted to the original
hard-fine represented C3/C4 and physical determinant labels. These
are existing actual numerical evaluators, not arbitrary scalar
callbacks. The actual selected scalar family retains its original
finite key/variant embedding; all other original optional families
remain separate. Determinant localPair is optional outside H200 only;
all ordered determinant tails are optional. For the determinant
evaluator this binds the genuine protected chart on which its full
actual hard-argument protectors are one, not a separated unguarded
coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)

abbrev ActualFirstTopDetScalarKey432:Type:=
  (ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel)⊕
  ((ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel)⊕
    ActualFirstPhysicalDeterminantLabel432 (FineLink N))

def actualFirstDeterminantOptionalAllowed432
    (requiredLocal:FineLink N→Bool):ActualFirstPhysicalDeterminantLabel432 (FineLink N)→Bool
  | .localPair e=>!(requiredLocal e)
  | .windowTail _ _ _ _ _=>true
  | .covarianceTail _ _ _=>true

variable {Seed H Z:Type}[Fintype Seed][Fintype H]
variable (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))
variable (row:ActualOrdinaryRowConstants)(top:ActualFlagshipWilsonTopFamily432)
variable (U:Z→Paper.GaugeField (N*2))(βunit:ℂ)
variable (eligible:ActualFirstTopDetScalarKey432 N→Bool)
variable (hard:ActualFirstTopDetScalarKey432 N→Finset (Paper.Lattice (N*2)×Fin 4))
variable (χ:Z→Paper.Lattice (N*2)×Fin 4→ℝ)
variable (requiredLocal:FineLink N→Bool)

def actualFirstTopDetSelectedScalar432 (z:Z):ActualFirstTopDetScalarKey432 N→ℂ
  | .inl k=>
      actualFirstHardFineTopC3ProtectedMayer432 N
        (actualFirstHardFineWilsonTopC3Bank432 N row top k) (U z) βunit
        (eligible (.inl k)) (hard (.inl k)) (χ z)
  | .inr (.inl k)=>
      actualFirstHardFineTopC4ProtectedMayer432 N
        (actualFirstHardFineWilsonTopC4Bank432 N row top k) (U z) βunit
        (eligible (.inr (.inl k))) (hard (.inr (.inl k))) (χ z)
  | .inr (.inr k)=>
      if eligible (.inr (.inr k)) && actualFirstDeterminantOptionalAllowed432 N requiredLocal k
      then actualFirstHeldDeterminantOptional432 N M L D z k else 0

/-- On an actual selected valid determinant tail no required H200
test is introduced; localPair obeys the original distinct role. -/
theorem actualFirstTopDetSelectedScalar_determinant432 (z:Z)
    (k:ActualFirstPhysicalDeterminantLabel432 (FineLink N))
    (h:eligible (.inr (.inr k))=true)
    (hOpt:actualFirstDeterminantOptionalAllowed432 N requiredLocal k=true):
    actualFirstTopDetSelectedScalar432 N M L D row top U βunit eligible hard χ requiredLocal z
      (.inr (.inr k))=actualFirstHeldDeterminantOptional432 N M L D z k:=by
  simp [actualFirstTopDetSelectedScalar432,h,hOpt]

/-- No selected optional determinant localPair at required H200. -/
theorem actualFirstTopDetSelectedScalar_requiredZero432 (z:Z)
    (e:FineLink N)(h:requiredLocal e=true):
    actualFirstTopDetSelectedScalar432 N M L D row top U βunit eligible hard χ requiredLocal z
      (.inr (.inr (.localPair e)))=0:=by
  simp [actualFirstTopDetSelectedScalar432,actualFirstDeterminantOptionalAllowed432,h]

/-- The original actual scalar S type may contain other physical
roles. Restrict to its actual registered selected top/determinant
subtype, with an injective original physical key/variant mapping.
No fresh selection or duplicate optional factor is made. -/
def actualFirstSelectedTopDetScalarReentry432 {S:Type*}
    (role:S↪ActualFirstTopDetScalarKey432 N)(z:Z)(s:S):ℂ:=
  actualFirstTopDetSelectedScalar432 N M L D row top U βunit eligible hard χ requiredLocal z (role s)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstTopDetSelectedScalar_determinant432
#print axioms Step17Source.Occupied.Marked.actualFirstTopDetSelectedScalar_requiredZero432
