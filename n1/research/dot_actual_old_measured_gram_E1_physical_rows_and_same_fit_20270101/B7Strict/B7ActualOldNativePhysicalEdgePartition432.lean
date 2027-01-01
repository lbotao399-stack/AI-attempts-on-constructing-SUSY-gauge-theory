import B7ActualOldNativeDoubledNodeAP432
import B7ActualOldDoubledHaarProductCoordinates432

/-! Literal native physical stored-edge decomposition at 2n.
The same two-half nodes map to author Cube.node via physical site equiv. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]
def alpha (e:Link n) : Link (2*n) := (siteNode e.1,e.2)
def delta (e:Link n) : Link (2*n) := (advance (siteNode e.1) e.2,e.2)

theorem advance_injective (a:Fin 4) :
    Function.Injective (fun x:Site (2*n)=>advance x a) := by
  rintro ⟨x0,x1,x2,x3⟩ ⟨y0,y1,y2,y3⟩ h
  fin_cases a <;> simp [advance] at h ⊢ <;> aesop

theorem alpha_injective : Function.Injective (alpha (n:=n)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  exact Prod.ext (siteNode_injective (congrArg Prod.fst h)) (congrArg (fun p:Link (2*n)=>p.2) h)
theorem delta_injective : Function.Injective (delta (n:=n)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  have h1 : a=b := congrArg Prod.snd h
  subst b
  exact Prod.ext (siteNode_injective (advance_injective a (congrArg Prod.fst h))) rfl

theorem oddNode_ne_evenNode (x y:Fin n) : oddNode x ≠ oddNode y+1 := by
  intro h
  have he:=congrArg Fin.val h
  have hn : 2≤n:=Nat.AtLeastTwo.prop
  have hx:=x.isLt
  have hy:=y.isLt
  simp only [oddNode,Fin.val_add,Fin.val_one'] at he
  rw [Nat.mod_eq_of_lt (by omega : 1<2*n)] at he
  by_cases hlast:y.val+1=n
  · have hh:2*y.val+1+1=2*n:=by omega
    rw [hh,Nat.mod_self] at he
    omega
  · have hh:2*y.val+1+1<2*n:=by omega
    rw [Nat.mod_eq_of_lt hh] at he
    omega

theorem alpha_ne_delta (e f:Link n) : alpha e≠delta f := by
  rintro h
  rcases e with ⟨x,a⟩
  rcases f with ⟨y,b⟩
  have ha : a=b := congrArg Prod.snd h
  subst b
  have hh:=congrArg Prod.fst h
  rcases x with ⟨x0,x1,x2,x3⟩
  rcases y with ⟨y0,y1,y2,y3⟩
  fin_cases a <;> simp [alpha,delta,siteNode,advance] at hh
  · exact oddNode_ne_evenNode x0 y0 hh.1
  · exact oddNode_ne_evenNode x1 y1 hh.2.1
  · exact oddNode_ne_evenNode x2 y2 hh.2.2.1
  · exact oddNode_ne_evenNode x3 y3 hh.2.2.2

def Unused (n:ℕ) [NeZero n] := {e:Link (2*n) // e∉Set.range (alpha (n:=n)) ∧ e∉Set.range (delta (n:=n))}

def actualEdgePartition :
    Link n ⊕ (Link n ⊕ Unused n) ≃ Link (2*n) :=
  Equiv.ofBijective (Sum.elim alpha (Sum.elim delta Subtype.val)) (by
    constructor
    · intro x y h
      rcases x with a|⟨a|a⟩ <;> rcases y with b|⟨b|b⟩
      · exact congrArg Sum.inl (alpha_injective h)
      · exact False.elim (alpha_ne_delta _ _ h)
      · exact False.elim (b.property.1 ⟨a,h⟩)
      · exact False.elim (alpha_ne_delta _ _ h.symm)
      · exact congrArg (fun i=>Sum.inr (Sum.inl i)) (delta_injective h)
      · exact False.elim (b.property.2 ⟨a,h⟩)
      · exact False.elim (a.property.1 ⟨b,h.symm⟩)
      · exact False.elim (a.property.2 ⟨b,h.symm⟩)
      · exact congrArg (fun i=>Sum.inr (Sum.inr i)) (Subtype.ext h)
    · intro e
      by_cases ha : e∈Set.range alpha
      · obtain ⟨i,rfl⟩:=ha
        exact ⟨.inl i,rfl⟩
      by_cases hd : e∈Set.range delta
      · obtain ⟨i,rfl⟩:=hd
        exact ⟨.inr (.inl i),rfl⟩
      exact ⟨.inr (.inr ⟨e,ha,hd⟩),rfl⟩)

end B7ActualOldNativeDoubledNode
