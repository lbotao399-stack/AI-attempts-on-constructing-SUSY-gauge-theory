import XuGap.HookBound

/-!
# Inverse Pauli transform of the three lower spacetime slots
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def pauliRead (μ : Fin 4) (v : SpinSlot → V) : V :=
  if μ = 0 then (1/2:ℂ) • (v (0,0) + v (1,1))
  else if μ = 1 then (1/2:ℂ) • (v (0,1) + v (1,0))
  else if μ = 2 then (Complex.I/2) • (v (0,1) - v (1,0))
  else (1/2:ℂ) • (v (0,0) - v (1,1))

theorem pauliRead_bispinor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (P : Fin 4 → Module.End ℂ D) (μ : Fin 4) :
    pauliRead μ (fun x => bispinor P x.1 x.2) = P μ := by
  fin_cases μ <;> simp [pauliRead,bispinor,smul_add,smul_sub,smul_smul,neg_mul,div_mul_eq_mul_div,Complex.I_mul_I] <;>
    module

theorem pauliRead_zero (μ : Fin 4) :
    pauliRead μ (fun _ => (0 : V)) = 0 := by
  simp [pauliRead]

theorem pauliRead_map (L : V →ₗ[ℂ] W) (μ : Fin 4) (v : SpinSlot → V) :
    L (pauliRead μ v) = pauliRead μ (fun x => L (v x)) := by
  unfold pauliRead
  split_ifs <;> simp

theorem pauliRead_star (L : V →ₛₗ[starRingEnd ℂ] W) (μ : Fin 4) (v : SpinSlot → V) :
    L (pauliRead μ v) = pauliRead μ (fun x => L (v x.swap)) := by
  unfold pauliRead
  split_ifs <;> simp [map_smulₛₗ,map_ofNat] <;> module

def cartesian (B : Tensor3 V) (μ ν ρ : Fin 4) : V :=
  pauliRead μ (fun x => pauliRead ν (fun y => pauliRead ρ (B x y)))

theorem cartesian_zero (L : V →ₗ[ℂ] W) (B : Tensor3 V)
    (h : ∀ x y z, L (B x y z) = 0) (μ ν ρ : Fin 4) :
    L (cartesian B μ ν ρ) = 0 := by
  simp only [cartesian,pauliRead_map,h,pauliRead_zero]

theorem cartesian_real (L : V →ₛₗ[starRingEnd ℂ] V) (B : Tensor3 V)
    (h : tensorMap L B = hookFlip B) (μ ν ρ : Fin 4) :
    L (cartesian B μ ν ρ) = cartesian B μ ν ρ := by
  have g (x y z : SpinSlot) : L (B x.swap y.swap z.swap) = B x y z := by
    change tensorMap L B x.swap y.swap z.swap = B x y z
    rw [h]
    rfl
  simp only [cartesian,pauliRead_star,g]

#print axioms XuGap.pauliRead_bispinor
#print axioms XuGap.pauliRead_zero
#print axioms XuGap.pauliRead_map
#print axioms XuGap.pauliRead_star
#print axioms XuGap.cartesian_zero
#print axioms XuGap.cartesian_real

end XuGap
