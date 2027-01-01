import ActualOldFullBankFiniteSumLinearity432

/-! Literal actual ordered bank product expands finite component
sublabel fibers independently at each numbered tuple POSITION.
Repeated compressed local labels still have separate positions;
external square-zero checks remain in the actual product.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {ExtLabel Out:Type}[LinearOrder ExtLabel][Fintype ExtLabel]
  [LinearOrder Out][Fintype Out]
local notation "Bank"=>ExternalBank (ExtLabel:=ExtLabel)(Out:=Out)
variable (odd:ExtLabel→Bool)

/-- Each original tuple position chooses its actual sublabel
fiber, including repeated compressed Γ label positions. -/
theorem actualOldFullBankOrderedProdFiniteFiber432 {n:ℕ}
    (T:Fin n→Type)[∀i,Fintype (T i)](A:∀i,T i→Bank)(I:Finset ExtLabel):
    actualFullBankOrderedProd odd (List.ofFn fun i=>fun x=>∑t:T i,A i t x) I=
      ∑f:∀i,T i,actualFullBankOrderedProd odd (List.ofFn fun i=>A i (f i)) I:=by
  classical
  induction n with
  | zero=>
    simp [actualFullBankOrderedProd,List.ofFn_zero]
  | succ n ih=>
    rw [List.ofFn_succ,actualFullBankOrderedProd]
    have hTail:actualFullBankOrderedProd odd
        (List.ofFn fun i:Fin n=>fun x=>∑t:T i.succ,A i.succ t x)=
      fun x=>∑f:∀i:Fin n,T i.succ,
        actualFullBankOrderedProd odd (List.ofFn fun i=>A i.succ (f i)) x:=by
      funext x
      exact ih (fun i=>T i.succ) (fun i=>A i.succ) x
    rw [hTail,actualOldFullExternalProductSumLeft432]
    simp_rw [actualOldFullExternalProductSumRight432]
    let e:(∀i:Fin(n+1),T i)≃(T 0×(∀i:Fin n,T i.succ)):=Equiv.piFinSucc T
    rw [←Fintype.sum_prod_type]
    apply (Fintype.sum_equiv e _ _ _).symm
    intro f
    rw [List.ofFn_succ,actualFullBankOrderedProd]
    rfl

end
end Step17Source.Occupied.Marked
