import ActualOldChronologicalScalarExtractionCharge432

/-! Exact original linear chronological selection on actual
incoming marked OCCURRENCE count, not cardinal of labels or
exterior degree. All original ordered tuples, flags and actual
omitted correction multiplicities are retained. -/
noncomputable section
open scoped BigOperators
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualExteriorCoefficientRead851
variable {E O Site Label:Type*}[Fintype E][LinearOrder E][Fintype O][LinearOrder O]
  [DecidableEq Site][Fintype Label][DecidableEq Label]
local notation "Bank"=>ExternalBank (ExtLabel:=E)(Out:=O)
variable (Γ:Label→ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=E)(Out:=O))
variable (odd:E→Bool)
variable (q:E→ZMod 4)(ch:O→ZMod 4)
variable (hΓ:∀l,actualOldExteriorCharge432 ch (∑i∈(Γ l).labels,q i) (Γ l).value)

def actualOldFullLinearRegular432{H:ℕ}(a:ActualFullRegularTuple Γ H):Bank:=
  if actualFullRegularMarkCount Γ a=1 then actualFullRegularTupleBank Γ odd a else fun _=>0

def actualOldFullLinearRestored432(F:Finset Label){H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):Bank:=
  if actualFullRestoredMarkCount Γ F mult=1 then actualFullRestoredPackingBank Γ F odd mult else fun _=>0

theorem actualOldFullLinearRegularGrade432{H:ℕ}(a:ActualFullRegularTuple Γ H):
    actualOldMarkedBankGrade432 q ch (actualOldFullLinearRegular432 Γ odd a):=by
  unfold actualOldFullLinearRegular432
  split
  · exact actualOldFullRegularTupleGrade432 q ch Γ hΓ odd a
  · exact fun I=>actualOldExteriorChargeZero432 ch _

theorem actualOldFullLinearRestoredGrade432(F:Finset Label){H:ℕ}
    (mult:actualFullOmittedRegular Γ F (H:=H)→ℕ):
    actualOldMarkedBankGrade432 q ch (actualOldFullLinearRestored432 Γ odd F mult):=by
  unfold actualOldFullLinearRestored432
  split
  · exact actualOldFullRestoredPackingGrade432 q ch Γ hΓ F odd mult
  · exact fun I=>actualOldExteriorChargeZero432 ch _

/-- The actual source's finite chosen regular tuples and restored
packings have their exact numerical coefficients. The original
allowed packing roster is supplied as an indexed type; repeated
packing labels are not identified by numerical equality. Any
additional rooted selection coefficient must be the actual source
coefficient, not an additional absolute price. -/
def actualOldFullLinearChronologicalBank432{H:ℕ}
    (R K:Type*)[Fintype R][Fintype K]
    (regular:R→ActualFullRegularTuple Γ H)
    (flag:K→Finset Label)
    (mult:∀k:K,actualFullOmittedRegular Γ (flag k) (H:=H)→ℕ):Bank:=
  fun I=>(∑r:R,actualOldFullLinearRegular432 Γ odd (regular r) I)+
    ∑k:K,actualOldFullLinearRestored432 Γ odd (flag k) (mult k) I

theorem actualOldFullLinearChronologicalGrade432{H:ℕ}
    (R K:Type*)[Fintype R][Fintype K]
    (regular:R→ActualFullRegularTuple Γ H)
    (flag:K→Finset Label)
    (mult:∀k:K,actualFullOmittedRegular Γ (flag k) (H:=H)→ℕ):
    actualOldMarkedBankGrade432 q ch
      (actualOldFullLinearChronologicalBank432 Γ odd R K regular flag mult):=by
  intro I out hn
  by_contra hbad
  apply hn
  unfold actualOldFullLinearChronologicalBank432
  rw [map_add,map_sum,map_sum]
  have hr:∀r:R,actualOutputCoefficient out (actualOldFullLinearRegular432 Γ odd (regular r) I)=0:=by
    intro r
    by_contra h;exact hbad (actualOldFullLinearRegularGrade432 Γ odd q ch hΓ (regular r) I out h)
  have hk:∀k:K,actualOutputCoefficient out (actualOldFullLinearRestored432 Γ odd (flag k) (mult k) I)=0:=by
    intro k
    by_contra h;exact hbad (actualOldFullLinearRestoredGrade432 Γ odd q ch hΓ (flag k) (mult k) I out h)
  simp [hr,hk]

end Step17Source.Occupied.Marked
