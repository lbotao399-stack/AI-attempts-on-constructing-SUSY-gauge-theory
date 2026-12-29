import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
/-- Exact four-axis alias split of the same original finer history:
full r=l+L r' (positive residue reps, periodicity supplies centered reps). -/
def originalShortAliasEquiv851 (L M:ℕ):
    ((Fin 4→Fin L)×(Fin 4→Fin M))≃(Fin 4→Fin (M*L)) where
  toFun z i:=finProdFinEquiv (z.2 i,z.1 i)
  invFun z:=(fun i=>(finProdFinEquiv.symm (z i)).2,fun i=>(finProdFinEquiv.symm (z i)).1)
  left_inv z:=by
    apply Prod.ext <;> funext i <;> simp
  right_inv z:=by
    funext i
    change finProdFinEquiv ((finProdFinEquiv.symm (z i)).1,(finProdFinEquiv.symm (z i)).2)=z i
    exact finProdFinEquiv.apply_symm_apply (z i)

theorem originalShortAliasVal851 (L M:ℕ)(l:Fin 4→Fin L)(r:Fin 4→Fin M)(i:Fin 4):
    ((originalShortAliasEquiv851 L M (l,r) i).val)= (l i).val+L*(r i).val:=rfl
variable {V:Type} [AddCommMonoid V]
/-- Group all aliases (not a truncated subset), preserving the actual
subsequent history. -/
theorem originalShortAliasSum851 (L M:ℕ)(f:(Fin 4→Fin (M*L))→V):
    (∑ r,f r)=∑ l:Fin 4→Fin L,∑ r:Fin 4→Fin M,f (originalShortAliasEquiv851 L M (l,r)):=by
  classical
  calc
    _=∑ z:(Fin 4→Fin L)×(Fin 4→Fin M),f (originalShortAliasEquiv851 L M z):=
      (Equiv.sum_comp (originalShortAliasEquiv851 L M) f).symm
    _= _:=Fintype.sum_prod_type (fun z:(Fin 4→Fin L)×(Fin 4→Fin M)=>f (originalShortAliasEquiv851 L M z))

/-- Literal alias momentum relation needed in Spin history(2):
M q_{l+Lr'}=q_l+2πr', coordinatewise. -/
theorem originalShortAliasMomentum851 (L M:ℕ)(hL:0<L)(hM:0<M)
    (p c:ℝ)(l:Fin 4→Fin L)(r:Fin 4→Fin M)(i:Fin 4):
    (M:ℝ)*((p+c*((originalShortAliasEquiv851 L M (l,r) i).val:ℝ))/((M*L:ℕ):ℝ))=
        (p+c*(l i).val)/(L:ℝ)+c*(r i).val:=by
  rw [originalShortAliasVal851,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have hL':(L:ℝ)≠0:=by exact_mod_cast hL.ne'
  have hM':(M:ℝ)≠0:=by exact_mod_cast hM.ne'
  field_simp
  ring
#print axioms originalShortAliasVal851
#print axioms originalShortAliasSum851
#print axioms originalShortAliasMomentum851
end
end XuGap.NativeSchwartz
