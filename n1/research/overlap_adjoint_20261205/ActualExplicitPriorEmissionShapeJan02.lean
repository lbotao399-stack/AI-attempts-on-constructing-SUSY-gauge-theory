import ActualOldEmittedPriorRoleBank432

/-! The literal previous emission source has independent ordered
keys, actual E/K grouping, and complete read lists; only raw and
positive price functions depend on current fine field. Build
the original source from one immutable prior structural roster
before constructing current Used, not an arbitrary read callback
evaluated on A.rawNative 0. Actual preceding integrated source
must provide these fields together; no numerical price or full
prior integration is asserted here. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
variable {N:ℕ+}{Q E K Mark Read:Type}
  [DecidableEq E][DecidableEq K][Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
structure ActualExplicitPriorEmissionShapeJan02 (Q E K Mark Read:Type) where
  keys:List Q
  nodup:keys.Nodup
  emission:Q→E⊕K
  reads:Q→Finset Mark→List Read

variable (S:ActualExplicitPriorEmissionShapeJan02 Q E K Mark Read)
variable (raw:Config N.val→Q→Finset Mark→Basis→ℂ)
variable (price:Config N.val→Q→Finset Mark→Basis→ℝ)
variable (hprice:∀U q,q∈S.keys→∀I A,‖raw U q I A‖≤price U q I A)

def actualExplicitPriorEmissionJan02 (U:Config N.val):
    ActualOldEmittedPhysicalRoleSource432 (N:=N)
      (Q:=Q)(E:=E)(K:=K)(Mark:=Mark)(Read:=Read) where
  keys:=S.keys
  nodup:=S.nodup
  emission:=S.emission
  raw:=raw U
  price:=price U
  priceBound:=hprice U
  reads:=S.reads

theorem actualExplicitPriorEmissionReadsJan02 (U V:Config N.val)(e:E⊕K)(I:Finset Mark):
    actualOldEmittedRoleReads432 (actualExplicitPriorEmissionJan02 S raw price hprice U) e I=
      actualOldEmittedRoleReads432 (actualExplicitPriorEmissionJan02 S raw price hprice V) e I:=rfl

/-- The numeric term is carried by its own actual old label;
no second source sum and no nonzero-based pruning. -/
theorem actualExplicitPriorEmissionCoefficientJan02 (U:Config N.val)(e:E⊕K)
    (I:Finset Mark)(A:Basis):
    actualOldEmittedRoleCoefficient432
      (actualExplicitPriorEmissionJan02 S raw price hprice U) e I A=
      ((S.keys.filter (fun q=>decide (S.emission q=e))).map (fun q=>raw U q I A)).sum:=rfl

end Step17Source.Occupied.Marked
