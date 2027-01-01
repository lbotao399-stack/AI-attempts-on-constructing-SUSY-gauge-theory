import B7ActualOldNativeDoubledParityReplica432
import Mathlib.Logic.Equiv.Fin.Basic

/-! Exact physical parent/parity partition and Wilson replica face multiplicities. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]
local instance (z:Site (2*n))(a:Fin 4):Decidable (isOdd z a):=by unfold isOdd; infer_instance
abbrev Parity := Fin 4→Fin 2

def parityCoord (x:Fin (2*n)) : Fin 2 := ⟨x.val%2,Nat.mod_lt _ (by decide)⟩
def parityAt (z:Site (2*n)) : Parity := fun a=>parityCoord (coord z a)
def liftCoord (x:Fin n)(b:Fin 2) : Fin (2*n) := ⟨2*x.val+b.val,by
  have hx:=x.isLt
  have hb:=b.isLt
  omega⟩
def cellSite (x:Site n)(b:Parity) : Site (2*n) :=
  (liftCoord x.1 (b 0),liftCoord x.2.1 (b 1),liftCoord x.2.2.1 (b 2),liftCoord x.2.2.2 (b 3))

theorem parent_liftCoord (x:Fin n)(b:Fin 2) :
    halfCoord (liftCoord x b)=x := by
  apply Fin.ext
  simp only [halfCoord,liftCoord]
  have hb:=b.isLt
  omega

theorem parity_liftCoord (x:Fin n)(b:Fin 2) :
    parityCoord (liftCoord x b)=b := by
  apply Fin.ext
  simp only [parityCoord,liftCoord]
  have hb:=b.isLt
  omega

theorem lift_parent_parity (z:Fin (2*n)) :
    liftCoord (halfCoord z) (parityCoord z)=z := by
  apply Fin.ext
  simp only [liftCoord,halfCoord,parityCoord]
  omega

theorem parent_cellSite (x:Site n)(b:Parity):parent (cellSite x b)=x:=by
  rcases x with ⟨x0,x1,x2,x3⟩
  simp [parent,cellSite,parent_liftCoord]

theorem parity_cellSite (x:Site n)(b:Parity):parityAt (cellSite x b)=b:=by
  funext a
  rcases x with ⟨x0,x1,x2,x3⟩
  fin_cases a <;> simp [parityAt,cellSite,coord,parity_liftCoord]

theorem cellSite_parent_parity (z:Site (2*n)):cellSite (parent z) (parityAt z)=z:=by
  rcases z with ⟨z0,z1,z2,z3⟩
  simp [cellSite,parent,parityAt,coord,lift_parent_parity]

def cellParityEquiv : Site n × Parity ≃ Site (2*n) where
  toFun p:=cellSite p.1 p.2
  invFun z:=(parent z,parityAt z)
  left_inv p:=Prod.ext (parent_cellSite _ _) (parity_cellSite _ _)
  right_inv:=cellSite_parent_parity

theorem odd_cellSite (x:Site n)(b:Parity)(a:Fin 4):
    isOdd (cellSite x b) a ↔ b a=1 := by
  change (parityAt (cellSite x b) a).val=1 ↔ b a=1
  rw [parity_cellSite]
  constructor
  · intro h; exact Fin.ext h
  · intro h; rw [h];rfl

theorem parity_pair_count (a b:Fin 4)(hab:a≠b):
    (Finset.univ.filter (fun p:Parity=>p a=1 ∧ p b=1)).card=4 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

theorem face_replica_sum (f:Site n→ℝ)(a b:Fin 4)(hab:a≠b):
    (∑z:Site (2*n),if isOdd z a ∧ isOdd z b then f (parent z) else 0)=
      4*∑x:Site n,f x := by
  classical
  rw [←cellParityEquiv.sum_comp]
  simp only [cellParityEquiv,Equiv.coe_fn_mk,Fintype.sum_prod_type,parent_cellSite,odd_cellSite]
  have h:∀x:Site n,(∑p:Parity,if p a=1 ∧ p b=1 then f x else 0)=4*f x:=by
    intro x
    rw [←Finset.sum_filter,Finset.sum_const,parity_pair_count a b hab]
    norm_num
  simp only [h,Finset.mul_sum]

end B7ActualOldNativeDoubledNode
