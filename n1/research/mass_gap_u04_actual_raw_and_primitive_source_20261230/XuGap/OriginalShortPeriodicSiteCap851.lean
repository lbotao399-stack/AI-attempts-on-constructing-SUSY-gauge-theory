import XuGap.OriginalShortCoverSiteSum851
import Mathlib.Data.ZMod.ValMinAbs
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable (N:ℕ)[NeZero N]
/-- Actual torus shortest signed representative at fixed anchor.
Antiperiodic signs may multiply line kernels, but do not change the
site measure or this injective representative. -/
def originalShortPeriodicDisplacement851 (b x:Fin 4→ZMod N)(a:Fin 4):ℤ :=
  (x a-b a).valMinAbs
def originalShortPeriodicLength851 (b x:Fin 4→ZMod N):ℕ :=
  ∑ a, (originalShortPeriodicDisplacement851 N b x a).natAbs
omit [NeZero N] in
theorem originalShortPeriodicDisplacement_injective851 (b:Fin 4→ZMod N):
    Function.Injective (originalShortPeriodicDisplacement851 N b):=by
  intro x y h
  funext a
  have he:=congrFun h a
  unfold originalShortPeriodicDisplacement851 at he
  have hh:x a-b a=y a-b a:=ZMod.injective_valMinAbs he
  calc
    x a=(x a-b a)+b a:=by simp
    _=(y a-b a)+b a:=by rw [hh]
    _=y a:=by simp
theorem originalShortPeriodicSiteCap851 (b:Fin 4→ZMod N)(ρ:ℝ)(hρ:0<ρ):
    ∑ x,Real.exp (-ρ*(originalShortPeriodicLength851 N b x:ℝ))≤originalShortSiteCap851 ρ:=by
  apply originalShortCoverSiteSum851 (originalShortPeriodicDisplacement851 N b)
    (originalShortPeriodicDisplacement_injective851 N b) (originalShortPeriodicLength851 N b) _ ρ hρ
  intro x a
  have hd:(originalShortPeriodicDisplacement851 N b x a).natAbs≤
      originalShortPeriodicLength851 N b x:=by
    unfold originalShortPeriodicLength851
    exact Finset.single_le_sum (f:=fun a=>(originalShortPeriodicDisplacement851 N b x a).natAbs)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
  omega
#print axioms originalShortPeriodicDisplacement_injective851
#print axioms originalShortPeriodicSiteCap851
end
end XuGap.NativeSchwartz
