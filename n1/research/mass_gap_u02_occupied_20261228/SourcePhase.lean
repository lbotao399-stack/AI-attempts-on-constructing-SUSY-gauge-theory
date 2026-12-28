import XuGap.ExteriorEquation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The source-to-field phase on the exterior algebra

The linear phase −i per slot equals the repository's left-source
sign on every even word. The original odd coefficients vanish.
-/

variable {I : Type} {k : ℕ}

def tilt : Acting I :=
  (ExteriorAlgebra.map ((-Complex.I) • (LinearMap.id : Module.End ℂ (Test I)))).toLinearMap

theorem tilt_empty : tilt (I := I) 1 = 1 :=
  map_one (ExteriorAlgebra.map ((-Complex.I) • (LinearMap.id : Module.End ℂ (Test I))))

theorem tilt_raw (u : Test I) (a : Bra I) :
    tilt (raw u a) = (-Complex.I) • raw u (tilt a) := by
  rw [raw_apply,raw_apply,gen,tilt]
  simp only [AlgHom.toLinearMap_apply,map_mul,ExteriorAlgebra.map_apply_ι,
    LinearMap.smul_apply,LinearMap.id_apply,map_smul,Algebra.mul_smul_comm]

theorem tilt_blade (f : Fin k → Test I) :
    tilt (blade f) = ((-Complex.I) ^ k) • blade f := by
  induction k with
  | zero => rw [blade_nil,tilt_empty,pow_zero,one_smul]
  | succ k ih =>
    obtain ⟨g,v,rfl⟩ : ∃ (g : Fin k → Test I) (v : Test I), f = Fin.snoc g v :=
      ⟨Fin.init f,f (Fin.last k),(Fin.snoc_init_self f).symm⟩
    rw [blade_snoc,← raw_apply,tilt_raw,ih,map_smul,smul_smul,pow_succ']

theorem tilt_remove [Fintype I] (z : Test I) (a : Bra I) :
    tilt (remove z a) = Complex.I • remove z (tilt a) := by
  induction a using CliffordAlgebra.right_induction with
  | algebraMap c =>
    simp only [Algebra.algebraMap_eq_smul_one,map_smul,tilt_empty,remove_empty,
      smul_zero,map_zero]
  | add a b h k => rw [map_add,map_add,h,k,map_add,map_add,smul_add]
  | mul_ι u a h =>
    change tilt (remove z (raw u a)) = Complex.I • remove z (tilt (raw u a))
    rw [remove_raw,map_sub,map_smul,tilt_raw,h,map_smul,tilt_raw,map_smul,
      remove_raw,smul_smul,smul_smul,neg_mul,mul_neg,Complex.I_mul_I,neg_neg,one_smul,one_smul]

theorem phase_even (hk : Even k) : (-Complex.I) ^ k = (-1:ℂ)^(k*(k-1)/2) := by
  rw [hk.neg_pow]
  obtain ⟨d,hd⟩ := hk
  cases d with
  | zero => simp [hd]
  | succ d =>
    rw [hd,← two_mul,pow_mul,Complex.I_sq,mul_assoc 2,Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      mul_comm (d+1),pow_mul,Odd.neg_one_pow (show Odd (2*(d+1)-1) from ⟨d,by omega⟩)]

#print axioms XuGap.OriginalMeasure.Occupied.tilt_empty
#print axioms XuGap.OriginalMeasure.Occupied.tilt_raw
#print axioms XuGap.OriginalMeasure.Occupied.tilt_blade
#print axioms XuGap.OriginalMeasure.Occupied.tilt_remove
#print axioms XuGap.OriginalMeasure.Occupied.phase_even

end XuGap.OriginalMeasure.Occupied
