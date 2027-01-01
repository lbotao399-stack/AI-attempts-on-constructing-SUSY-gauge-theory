import B7ActualOldSelectedPostNumericReadAgreement432
import ActualOldSelectedComponentPostReadRegistry432
import B7ActualOldSymSelectedGraphNumericCompleteRead432
import B7ActualOldSymSelectedScalarHeldNumericCompleteRead432

/-! Direct selected post product complete-read receiver.
Actual finite graph and scalar held path coefficients come
from their concrete physical read theorems. Only actual
selected numbered graph/closed roles, not unrelated dense
banks, enter the exterior product. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickOrderedRecords851
open scoped Matrix BigOperators
noncomputable section
variable {G Chart:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:ActualHeldPathFamily Chart G G)


section Component
open Paper.ActualAuthorGeneratedExteriorRead432
variable {N M:ℕ+}
variable {Old Seed K Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey D.shape):=by
  letI:∀p q:G,Fintype (D.shape.Path p q):=D.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog.shape):=by
  letI:∀p:G,Fintype (SLog.shape.Path p p):=fun p=>SLog.shape.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey D.shape SLog.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank

variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)



variable {Read:Type}
variable (z0:Chart)(agree:Chart→Read→Prop)
variable (rD:ActualPathReadRegistry432 D.shape Read)(rS:ActualPathReadRegistry432 SLog.shape Read)
/-- Actual direct physical finite graph and closed scalar read
theorems give precisely these chosen coefficient implications.
Scalar complete list now includes actual R/J pair-loop queries
before graph. Raw held Scl has its separate held coarse packet
and actual numerical read equality in the scalar theorem;
it is not a repaired-coarse token. -/
variable (hDRead:∀z i j p,(∀e∈rD i j p,agree z e)→D.coeff z0 i j p=D.coeff z i j p)
variable (hSRead:∀z i j p,(∀e∈rS i j p,agree z e)→SLog.coeff z0 i j p=SLog.coeff z i j p)

theorem actualOldSelectedComponentPostCompleteRegistryReadEq432(h:ℝ)(z:Chart)
    (hQuery:∀e∈actualOldSelectedComponentPostReadList432 D SLog rD rS mult L cutN Bset Kset O read c,agree z e):
    actualLocalPostWickProduct (D.at z0) (SLog.at z0) mult N M L cutN Bset Kset O read c h=
      actualLocalPostWickProduct (D.at z) (SLog.at z) mult N M L cutN Bset Kset O read c h:=by
  apply actualOldSelectedComponentPostReadEq432 D SLog mult L cutN Bset Kset O read c h z0 z
  · intro r hr
    apply hDRead
    intro e he
    apply hQuery e
    unfold actualOldSelectedComponentPostReadList432
    exact List.mem_flatMap.mpr ⟨some (.inl r),hr,he⟩
  · intro r hr
    apply hSRead
    intro e he
    apply hQuery e
    unfold actualOldSelectedComponentPostReadList432
    exact List.mem_flatMap.mpr ⟨some (.inr r),hr,he⟩

end Component
end
end Step17Source.Occupied.Marked
