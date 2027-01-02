import ActualOldOrdinaryOriginalGinEnvelope432
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped ENNReal
variable {N:ℕ}{Read:Type}
/-- Historical B7ActualOldBareFirstStationaryTemplate432 blob73e71b27
has empty microscopic key1,key2 and zero measured G1/G2. This native empty
bank is for bare initialization only. -/
def actualOldOrdinaryOriginalBareGin432 (_a:ℝ):ActualOldOrdinaryOriginalFineBank432 N Read:=ActualCountableColorPath.zero

def actualOldOrdinaryOriginalBareGinReserve432 (a:ℝ):ActualOldOrdinaryOriginalPathReserve432 a
    (actualOldOrdinaryOriginalBareGin432 (N:=N) (Read:=Read) a)
    (actualOldOrdinaryOriginalBareGin432 (N:=N) (Read:=Read) (2*a)) where
  equiv _ _:=Equiv.refl _
  coeff_eq _ _ p:=Empty.elim p
  lift_eq _ _ p:=Empty.elim p
  reads_eq _ _ p:=Empty.elim p
  reserve _ _ p:=Empty.elim p

theorem actualOldOrdinaryOriginalBareGinEndpoint432 (a:ℝ):
    actualOldOrdinaryPathEndpointSupport432 (actualOldOrdinaryOriginalBareGin432 (N:=N) (Read:=Read) a) Prod.fst Prod.fst:=by
  intro i j p; exact Empty.elim p

theorem actualOldOrdinaryOriginalBareGinMass432 (a:ℝ)(b:ℝ≥0∞):
    actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalBareGin432 (N:=N) (Read:=Read) a) b:=by
  constructor <;> intro i c <;> simp [actualOldOrdinaryOriginalBareGin432,ActualCountableColorPath.positiveRowMass,
    ActualCountableColorPath.positiveColumnMass,ActualCountableColorPath.positiveEntryMass,ActualCountableColorPath.zero]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBareGinReserve432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBareGinEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalBareGinMass432
