import XuGap.ContactFactor

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Moving fields past a finite exterior contact polynomial
-/

variable {I : Type} [Fintype I]

structure Shear (P : Bra I) (d : Test I → Test I) : Prop where
  empty : sourceAction P 1 = 1
  contract : ∀ z a, sourceAction P (remove z a) = remove z (sourceAction P a)
  field : ∀ u a, sourceAction P (raw u a) =
    raw u (sourceAction P a) + remove (d u) (sourceAction P a)

theorem trivial_shear : Shear (1 : Bra I) (fun _ => 0) where
  empty := by rw [map_one sourceAction,Module.End.one_apply]
  contract := by intros; rw [map_one,Module.End.one_apply,Module.End.one_apply]
  field := by
    intros
    rw [map_one,Module.End.one_apply,Module.End.one_apply,map_zero,LinearMap.zero_apply,add_zero]

theorem Shear.prod {P Q : Bra I} {d e : Test I → Test I}
    (h : Shear P d) (k : Shear Q e) : Shear (P*Q) (fun u => d u + e u) where
  empty := by rw [map_mul,Module.End.mul_apply,k.empty,h.empty]
  contract := by
    intro z a
    rw [map_mul,Module.End.mul_apply,k.contract,h.contract,Module.End.mul_apply]
  field := by
    intro u a
    rw [map_mul,Module.End.mul_apply,k.field,map_add,h.field,h.contract,
      Module.End.mul_apply,map_add,LinearMap.add_apply,add_assoc]

def kick (u v f : Test I) : Test I := (u ⬝ᵥ f) • v - (v ⬝ᵥ f) • u

theorem kick_repeat (u v f : Test I) (a : Bra I) :
    remove (kick u v f) (remove u (remove v a)) = 0 := by
  rw [kick,map_sub,map_smul,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,remove_repeat,remove_anti v u,remove_repeat,
    map_zero,neg_zero,smul_zero,smul_zero,sub_self]

theorem kick_raw (u v f : Test I) (a : Bra I) :
    remove u (remove v (raw f a)) =
      raw f (remove u (remove v a)) - remove (kick u v f) a := by
  rw [remove_raw,map_sub,map_smul,remove_raw,
    kick,map_sub,map_smul,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.smul_apply]
  abel

#print axioms XuGap.OriginalMeasure.Occupied.trivial_shear
#print axioms XuGap.OriginalMeasure.Occupied.Shear.prod
#print axioms XuGap.OriginalMeasure.Occupied.kick_repeat
#print axioms XuGap.OriginalMeasure.Occupied.kick_raw

end XuGap.OriginalMeasure.Occupied
