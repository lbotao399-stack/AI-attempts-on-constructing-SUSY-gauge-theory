import OriginalActualGeneratedSeedGeometry851
namespace Step17Source.Occupied.HardTwo
noncomputable section
abbrev ActualGasFactorKey (Seed K Optional:Type*):=Seed⊕(K⊕Optional)
variable {Seed K Optional:Type*}
variable [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
structure ActualFiniteGasSelection where
  mandatorySeed:Finset Seed
  incomingK:Finset K
  optional:Finset Optional
def actualGasSelectedBank (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional)):
    Finset (ActualGasFactorKey Seed K Optional):=
  S.mandatorySeed.image Sum.inl ∪
    (S.incomingK.image (fun k=>Sum.inr (Sum.inl k)) ∪
     S.optional.image (fun k=>Sum.inr (Sum.inr k)))
variable (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional))
abbrev ActualSelectedGasKey:= {k // k∈actualGasSelectedBank S}
variable {E:Type*}[Fintype E][DecidableEq E]
variable (mult:E→ℕ)
abbrev ActualIncomingRegularCopy:=Σ e:E, Fin (mult e)
abbrev ActualOccupiedOptionalKey:=Optional⊕ActualIncomingRegularCopy mult
def actualOccupiedSelectedBank (B:Finset Seed)(Kset:Finset K)(O:Finset Optional):
    ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=ActualOccupiedOptionalKey (Optional:=Optional) mult) where
  mandatorySeed:=B
  incomingK:=Kset
  optional:=O.image Sum.inl ∪ Finset.univ.image Sum.inr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOccupiedSelectedBank
