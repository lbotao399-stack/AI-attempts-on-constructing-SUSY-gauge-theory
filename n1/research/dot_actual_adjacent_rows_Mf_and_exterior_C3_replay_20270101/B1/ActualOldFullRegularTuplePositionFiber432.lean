import ActualOldFullActivityFiberSum432

/-! Exact original completed local activity sublabel sum at
each numbered position of a fixed ordered regular tuple.
The original shape-dependent Ursell and factorial are fixed
across the genuine fiber of this tuple, not separately chosen
for its different scalar/color sources. Mark occurrence count
and physical support are fixed by the actual original tuple;
their correspondence is a source receipt. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {Site ExtLabel Out:Type}[DecidableEq Site]
  [LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=ExtLabel)(Out:=Out)
variable (odd:ExtLabel→Bool)
variable {n:ℕ}(T:Fin n→Type)[∀i,Fintype (T i)]
variable (A:Fin n→Activity)(G:∀i,T i→Activity)
variable (hMark:∀i t,(G i t).markedInput=(A i).markedInput)

theorem actualOldFullRegularTuplePositionFiber432(c:ℂ)(I:Finset ExtLabel):
    c • actualFullBankOrderedProd odd
      (List.ofFn fun i=>(actualOldFullActivityFiberSum432 (A i) (G i)).bank) I=
      ∑f:∀i,T i,c • actualFullBankOrderedProd odd
        (List.ofFn fun i=>(G i (f i)).bank) I:=by
  classical
  have he:∀i:Fin n,(actualOldFullActivityFiberSum432 (A i) (G i)).bank=
      fun I=>∑t:T i,(G i t).bank I:=by
    intro i
    funext I
    exact actualOldFullActivityFiberBank432 (A i) (G i) (hMark i) I
  simp_rw [he]
  rw [actualOldFullBankOrderedProdFiniteFiber432,Finset.smul_sum]

end
end Step17Source.Occupied.Marked
