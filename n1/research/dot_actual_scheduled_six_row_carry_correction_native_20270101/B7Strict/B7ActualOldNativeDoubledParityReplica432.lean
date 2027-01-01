import B7ActualOldNativeSameRawTwoHopShift432

/-! Actual raw parity replica in the literal native 2n physical site chart. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

def halfCoord (x:Fin (2*n)) : Fin n := ⟨x.val/2,by have h:=x.isLt; omega⟩
def parent (z:Site (2*n)) : Site n :=
  (halfCoord z.1,halfCoord z.2.1,halfCoord z.2.2.1,halfCoord z.2.2.2)
def isOdd (z:Site (2*n)) (a:Fin 4) : Prop := (coord z a).val%2=1
local instance (z:Site (2*n))(a:Fin 4):Decidable (isOdd z a):=by unfold isOdd; infer_instance

theorem halfOdd (x:Fin n) : halfCoord (oddNode x)=x := by
  apply Fin.ext
  simp only [halfCoord,oddNode]
  omega

theorem parityOdd (x:Fin n) : (oddNode x).val%2=1 := by
  simp only [oddNode]
  omega

theorem parityNext (x:Fin (2*n)) :
    (x+1).val%2 = 1-x.val%2 := by
  have hn:2≤n:=Nat.AtLeastTwo.prop
  have hx:=x.isLt
  simp only [Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1<2*n)]
  by_cases h:x.val+1=2*n
  · rw [h,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : x.val+1<2*n)]
    omega

theorem halfNextEven (x:Fin (2*n)) (h:x.val%2=0) :
    halfCoord (x+1)=halfCoord x := by
  apply Fin.ext
  have hn:2≤n:=Nat.AtLeastTwo.prop
  have hx:=x.isLt
  simp only [halfCoord,Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1<2*n),Nat.mod_eq_of_lt (by omega : x.val+1<2*n)]
  omega

theorem halfNextOdd (x:Fin (2*n)) (h:x.val%2=1) :
    halfCoord (x+1)=halfCoord x+1 := by
  apply Fin.ext
  have hn:2≤n:=Nat.AtLeastTwo.prop
  have hx:=x.isLt
  simp only [halfCoord,Fin.val_add,Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega : 1<2*n),Nat.mod_eq_of_lt (by omega : 1<n)]
  by_cases hlast:x.val+1=2*n
  · rw [hlast,Nat.mod_self]
    have hh:x.val/2+1=n:=by omega
    rw [hh,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : x.val+1<2*n),Nat.mod_eq_of_lt (by omega : x.val/2+1<n)]
    omega

theorem parent_node (x:Site n) : parent (siteNode x)=x := by
  rcases x with ⟨a,b,c,d⟩
  simp [parent,siteNode,halfOdd]

theorem node_odd (x:Site n)(a:Fin 4):isOdd (siteNode x) a:=by
  rcases x with ⟨a0,a1,a2,a3⟩
  fin_cases a <;> simp [isOdd,siteNode,coord,parityOdd]

theorem advance_odd_other (z:Site (2*n))(a b:Fin 4)(h:a≠b):
    isOdd (advance z a) b ↔ isOdd z b := by
  rcases z with ⟨z0,z1,z2,z3⟩
  fin_cases a <;> fin_cases b <;> simp_all [isOdd,advance,coord]

theorem advance_odd_self (z:Site (2*n))(a:Fin 4):
    isOdd (advance z a) a ↔ ¬isOdd z a := by
  rcases z with ⟨z0,z1,z2,z3⟩
  fin_cases a <;> simp [isOdd,advance,coord,parityNext] <;> omega

theorem parent_advance_odd (z:Site (2*n))(a:Fin 4)(h:isOdd z a):
    parent (advance z a)=advance (parent z) a := by
  rcases z with ⟨z0,z1,z2,z3⟩
  fin_cases a <;> simp [isOdd,coord] at h <;> simp [parent,advance,halfNextOdd _ h]

theorem parent_advance_even (z:Site (2*n))(a:Fin 4)(h:¬isOdd z a):
    parent (advance z a)=parent z := by
  rcases z with ⟨z0,z1,z2,z3⟩
  fin_cases a <;> simp [isOdd,coord] at h <;>
    simp [parent,advance,halfNextEven _ (by omega)]

def parityReplica (l:Config n) : Config (2*n) :=
  fun e=>if isOdd e.1 e.2 then l (parent e.1,e.2) else 1

theorem replica_center (l:Config n) : centerLinks (parityReplica l)=l := by
  funext e
  rcases e with ⟨x,a⟩
  have ho:=node_odd x a
  have he:¬isOdd (advance (siteNode x) a) a:=fun h=>
    (advance_odd_self _ _).mp h ho
  simp [centerLinks,parityReplica,ho,he,parent_node]

def groupFace {m:ℕ} [NeZero m] (U:Config m)(z:Site m)(a b:Fin 4) :=
  U (z,a)*U (advance z a,b)*(U (advance z b,a))⁻¹*(U (z,b))⁻¹

theorem replica_face (l:Config n)(z:Site (2*n))(a b:Fin 4)(hab:a≠b):
    groupFace (parityReplica l) z a b =
      if isOdd z a ∧ isOdd z b then groupFace l (parent z) a b else 1 := by
  have ha:=advance_odd_other z b a (Ne.symm hab)
  have hb:=advance_odd_other z a b hab
  by_cases h1:isOdd z a <;> by_cases h2:isOdd z b
  · simp [groupFace,parityReplica,h1,h2,ha.mpr h1,hb.mpr h2,parent_advance_odd _ _ h1,parent_advance_odd _ _ h2]
  · have h2':¬isOdd (advance z a) b:=fun h=>h2 (hb.mp h)
    simp [groupFace,parityReplica,h1,h2,ha.mpr h1,h2',parent_advance_even _ _ h2]
  · have h1':¬isOdd (advance z b) a:=fun h=>h1 (ha.mp h)
    simp [groupFace,parityReplica,h1,h2,h1',hb.mpr h2,parent_advance_even _ _ h1]
  · have h1':¬isOdd (advance z b) a:=fun h=>h1 (ha.mp h)
    have h2':¬isOdd (advance z a) b:=fun h=>h2 (hb.mp h)
    simp [groupFace,parityReplica,h1,h2,h1',h2']

end B7ActualOldNativeDoubledNode
