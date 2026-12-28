import XuGap.TracePair
import XuGap.CyclicPair

/-!
# Removing the Weyl hook projector inside the physical pairing
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Module ℂ Y] [IsScalarTower ℝ ℂ Y]
    (Q : V →ₗ[ℂ] HookFn →ₗ[ℝ] Y)
    {f : HookIdx → HookIdx → HookIdx → HookFn}
    (D : Tensor3 V)


theorem hookContract_skew (h : IsHook f) :
    hookContract Q f (hookSkew D) = hookContract Q f D := by
  change hookContract Q f ((1/2:ℂ) • (D - swapFirst D)) = _
  rw [map_smul,map_sub,hookContract_swap Q D h]
  module

theorem hookContract_project (h : IsHook f) :
    hookContract Q f (hookProject D) = hookContract Q f D := by
  let A := hookSkew D
  let T := spinInsertion (spinTrace A)
  change hookContract Q f (A - (1/3:ℂ) • (A + hookCycle A + hookCycle (hookCycle A)) -
      (1/3:ℂ) • (T - swapFirst T)) = _
  rw [map_sub,map_sub,map_smul,map_smul,hookContract_cycle Q A h,map_sub,
    hookContract_swap Q T h,hookContract_trace Q _ h]
  simp only [smul_zero,neg_zero,sub_zero]
  exact hookContract_skew Q D h

theorem hookContract_signed (h : IsHook f) :
    (∑ i, ∑ j, ∑ k, tensorWeight i j k • Q (cartesian (hookProject D) i j k) (f i j k)) =
      ∑ i, ∑ j, ∑ k, tensorWeight i j k • Q (cartesian D i j k) (f i j k) := by
  rw [← hookContract_weight,← hookContract_weight,hookContract_project Q D h.weighted]

#print axioms XuGap.hookContract_skew
#print axioms XuGap.hookContract_project
#print axioms XuGap.hookContract_signed

end XuGap
