import ActualOldFullRegularTuplePositionFiber432

/-! Direct actual original regular connected tuple bank reentry.
Each numbered compressed tuple position has its complete original
local activity fiber. True original tuple eligibility (D empty),
actual same support graph/Ursell and length, and full expanded
roster supplied separately by exact geometry. Repeated labels
remain different positions. Original factorial applied once.
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {Site ExtLabel Out Label Label':Type}[DecidableEq Site]
  [LinearOrder ExtLabel][Fintype ExtLabel][LinearOrder Out][Fintype Out]
  [Fintype Label][DecidableEq Label][Fintype Label'][DecidableEq Label']
local notation "Activity"=>ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=ExtLabel)(Out:=Out)
local notation "Bank"=>ExternalBank (ExtLabel:=ExtLabel)(Out:=Out)
variable (Γ:Label→Activity)(Δ:Label'→Activity)(odd:ExtLabel→Bool)
variable {H:ℕ}(a:ActualFullRegularTuple Δ H)
local notation "n"=>a.1.val
variable (T:Fin n→Type)[∀i,Fintype (T i)]
variable (G:∀i,T i→Activity)
variable (b:(∀i,T i)→ActualFullRegularTuple Γ H)
variable (hLen:∀f,(b f).1.val=n)
variable (hLabels:∀(f:∀i,T i)(i:Fin n),
  Γ ((b f).2 (Fin.cast (hLen f).symm i)).1=G i (f i))
variable (hMark:∀i t,(G i t).markedInput=(Δ (a.2 i).1).markedInput)
variable (hValue:∀i,(Δ (a.2 i).1).value=∑t:T i,(G i t).value)
variable (hUrsell:∀f,actualRegularTupleUrsell (actualFullActivityShape Γ) (b f)=
  actualRegularTupleUrsell (actualFullActivityShape Δ) a)

theorem actualOldFullRegularActualTupleFiniteFiber432(I:Finset ExtLabel):
    actualFullRegularTupleBank Δ odd a I=
      ∑f:∀i,T i,actualFullRegularTupleBank Γ odd (b f) I:=by
  classical
  by_cases hn:n=0
  · simp [actualFullRegularTupleBank,hn,hLen]
  · have hb0:∀f,(b f).1.val≠0:=fun f=>by rw [hLen];exact hn
    have he:∀i,actualOldFullActivityFiberSum432 (Δ (a.2 i).1) (G i)=Δ (a.2 i).1:=by
      intro i
      unfold actualOldFullActivityFiberSum432
      rw [←hValue]
    have hList:∀f,
        (List.ofFn fun i:Fin (b f).1.val=>(Γ ((b f).2 i).1).bank)=
          List.ofFn fun i:Fin n=>(G i (f i)).bank:=by
      intro f
      generalize hLen f = hn'
      cases hn'
      simp_rw [←hLabels f]
      rfl
    unfold actualFullRegularTupleBank
    simp only [hn,if_false,hb0,hLen,hUrsell,hList]
    simp_rw [←he]
    exact actualOldFullRegularTuplePositionFiber432 odd T
      (fun i=>Δ (a.2 i).1) G hMark
      ((actualRegularTupleUrsell (actualFullActivityShape Δ) a:ℂ)/(n.factorial:ℂ)) I

end
end Step17Source.Occupied.Marked
