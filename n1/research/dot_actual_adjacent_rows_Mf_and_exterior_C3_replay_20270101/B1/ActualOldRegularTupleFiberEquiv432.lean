import ActualOldRegularTupleProjection432

/-! Literal finite fiber equivalence of the original ordered
regular tuple type (actual length k≤H, every numbered position
chooses one actual D-empty label, repeated labels allowed).
Compression is purely at completed local activity label; no
graph/path numerical equality implied. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {Site Label Label':Type}[DecidableEq Site]
  [Fintype Label][DecidableEq Label][Fintype Label'][DecidableEq Label']
variable (Γ:Label→ActualIntegratedGasRecord (Site:=Site))
variable (Δ:Label'→ActualIntegratedGasRecord (Site:=Site))
variable (p:Label→Label')
variable (hX:∀l,(Γ l).X=(Δ(p l)).X)(hD:∀l,(Γ l).D=(Δ(p l)).D)

def ActualOldRegularLabelFiber432(l:ActualRegularGasLabel Δ):Type:=
  {r:ActualRegularGasLabel Γ//actualOldRegularLabelProjection432 Γ Δ p hD r=l}

local instance (l:ActualRegularGasLabel Δ):Fintype (ActualOldRegularLabelFiber432 Γ Δ p hD l):=
  Fintype.ofFinite _

def actualOldRegularTupleFiberEquiv432(H:ℕ):
    ActualRegularOrderedTuple Γ H≃
      (Σa:ActualRegularOrderedTuple Δ H,∀i:Fin a.1.val,
        ActualOldRegularLabelFiber432 Γ Δ p hD (a.2 i)) where
  toFun a:=⟨actualOldRegularTupleProjection432 Γ Δ p hD a,fun i=>⟨a.2 i,rfl⟩⟩
  invFun a:=⟨a.1.1,fun i=>(a.2 i).val⟩
  left_inv a:=by rcases a with ⟨k,f⟩;rfl
  right_inv a:=by
    rcases a with ⟨⟨k,f⟩,b⟩
    have he:(fun i:Fin k.val=>actualOldRegularLabelProjection432 Γ Δ p hD (b i).val)=f:=
      funext fun i=>(b i).property
    apply Sigma.ext
    · exact congrArg (fun f:Fin k.val→ActualRegularGasLabel Δ=>Sigma.mk k f) he
    · cases he
      apply heq_of_eq
      funext i
      exact Subtype.ext rfl

def actualOldRegularTupleLift432 {H:ℕ}(a:ActualRegularOrderedTuple Δ H)
    (f:∀i:Fin a.1.val,ActualOldRegularLabelFiber432 Γ Δ p hD (a.2 i)):
    ActualRegularOrderedTuple Γ H:=
  ⟨a.1,fun i=>(f i).val⟩

theorem actualOldRegularTupleLiftProjection432 {H:ℕ}(a:ActualRegularOrderedTuple Δ H)
    (f:∀i:Fin a.1.val,ActualOldRegularLabelFiber432 Γ Δ p hD (a.2 i)):
    actualOldRegularTupleProjection432 Γ Δ p hD
      (actualOldRegularTupleLift432 Γ Δ p hD a f)=a:=by
  rcases a with ⟨k,g⟩
  exact congrArg (fun g:Fin k.val→ActualRegularGasLabel Δ=>Sigma.mk k g)
    (funext fun i=>(f i).property)

theorem actualOldRegularTupleLiftSupport432 {H:ℕ}(a:ActualRegularOrderedTuple Δ H)
    (f:∀i:Fin a.1.val,ActualOldRegularLabelFiber432 Γ Δ p hD (a.2 i)):
    actualRegularTupleSupport Γ (actualOldRegularTupleLift432 Γ Δ p hD a f)=
      actualRegularTupleSupport Δ a:=by
  rw [actualOldRegularTupleProjectionSupport432 Γ Δ p hX hD,
    actualOldRegularTupleLiftProjection432]

theorem actualOldRegularTupleLiftUrsell432 {H:ℕ}(a:ActualRegularOrderedTuple Δ H)
    (f:∀i:Fin a.1.val,ActualOldRegularLabelFiber432 Γ Δ p hD (a.2 i)):
    actualRegularTupleUrsell Γ (actualOldRegularTupleLift432 Γ Δ p hD a f)=
      actualRegularTupleUrsell Δ a:=by
  rw [actualOldRegularTupleProjectionUrsell432 Γ Δ p hX hD,
    actualOldRegularTupleLiftProjection432]

end
end Step17Source.Occupied.Marked
