import ActualNativeWeightedShortLongBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {I J K Read:Type}

/-- Reweighting is defined on the original occurrence type, without
transport through potentially non-definitional cross-weight paths. -/
theorem actualNativeStrengthenedWeightMul432(A:ActualCountableColorPath I J Read)(B:ActualCountableColorPath J K Read)
    (lA:∀i j,A.Path i j→ℝ)(lB:∀i j,B.Path i j→ℝ)(ν:ℝ):
    actualNativeStrengthenedWeight432 (A.mul B) (fun i k p=>lA i p.1 p.2.1+lB p.1 k p.2.2) ν=
      (actualNativeStrengthenedWeight432 A lA ν).mul (actualNativeStrengthenedWeight432 B lB ν):=by
  unfold actualNativeStrengthenedWeight432 ActualCountableColorPath.mul
  congr 1
  funext i k p
  rw [mul_add,Real.exp_add]
  ring

theorem actualNativeStrengthenedWeightAdd432(A B:ActualCountableColorPath I J Read)
    (lA:∀i j,A.Path i j→ℝ)(lB:∀i j,B.Path i j→ℝ)(ν:ℝ):
    actualNativeStrengthenedWeight432 (A.add B) (fun i j p=>Sum.elim (lA i j) (lB i j) p) ν=
      (actualNativeStrengthenedWeight432 A lA ν).add (actualNativeStrengthenedWeight432 B lB ν):=by
  unfold actualNativeStrengthenedWeight432 ActualCountableColorPath.add
  congr 1
  funext i j p
  cases p <;> rfl

theorem actualNativeStrengthenedWeightAdj432(A:ActualCountableColorPath I J Read)
    (lA:∀i j,A.Path i j→ℝ)(ν:ℝ):
    actualNativeStrengthenedWeight432 A.adj (fun j i p=>lA i j p) ν=
      (actualNativeStrengthenedWeight432 A lA ν).adj:=rfl

theorem actualNativeStrengthenedWeightScale432(A:ActualCountableColorPath I J Read)
    (lA:∀i j,A.Path i j→ℝ)(ν:ℝ)(z:ℂ):
    actualNativeStrengthenedWeight432 (A.scale z) lA ν=
      (actualNativeStrengthenedWeight432 A lA ν).scale z:=rfl

theorem actualNativeStrengthenedWeightSeries432(A:ℕ→ActualCountableColorPath I J Read)
    (lA:∀k i j,(A k).Path i j→ℝ)(ν:ℝ)(c:ℕ→ℂ):
    actualNativeStrengthenedWeight432 (ActualCountableColorPath.series c A) (fun i j p=>lA p.1 i j p.2) ν=
      ActualCountableColorPath.series c (fun k=>actualNativeStrengthenedWeight432 (A k) (lA k) ν):=rfl

theorem actualNativeStrengthenedWeightOne432 [DecidableEq I](ν:ℝ):
    actualNativeStrengthenedWeight432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) (fun _ _ _=>0) ν=
      ActualCountableColorPath.one:=by
  unfold actualNativeStrengthenedWeight432 ActualCountableColorPath.one
  congr 1
  funext i j p
  simp

#print axioms actualNativeStrengthenedWeightMul432
#print axioms actualNativeStrengthenedWeightAdd432
#print axioms actualNativeStrengthenedWeightAdj432
#print axioms actualNativeStrengthenedWeightScale432
#print axioms actualNativeStrengthenedWeightSeries432
#print axioms actualNativeStrengthenedWeightOne432
end
end Step17Source.Occupied.Marked
