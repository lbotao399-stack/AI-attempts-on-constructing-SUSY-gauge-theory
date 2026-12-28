import XuGap.ExtremalSpan

/-!
# Recovering mixed spin coefficients in an algebraic submodule

Use the finite pure-spin spanning set on an arbitrary nonempty
open set. The receiving space need not be finite dimensional.
-/
noncomputable section
open Set
open scoped ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 700000
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] {m n : ℕ}

def spinValue (A : Fin m → Fin n → Y) : SpinSlots m n →ₗ[ℂ] Y where
  toFun u := ∑ i, ∑ j, u (i,j) • A i j
  map_add' u v := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z u := by
    simp only [Pi.smul_apply,smul_eq_mul,smul_smul,RingHom.id_apply,Finset.smul_sum]

theorem spin_member (P : Submodule ℂ Y) (A : Fin m → Fin n → Y)
    {U : Set ℂ} (ho : IsOpen U) (hu : U.Nonempty)
    (h : ∀ z ∈ U, spinValue A (extremal m n z) ∈ P) (i : Fin m) (j : Fin n) : A i j ∈ P := by
  obtain ⟨z,hz,hc⟩ := extremal_finite m n ho hu
  let v : SpinSlots m n := fun p => if p = (i,j) then 1 else 0
  have hv : spinValue A v = A i j := by
    simp [spinValue,v,ite_smul,ite_and]
  obtain ⟨c,hc⟩ := hc v
  rw [← hv,← hc,map_sum]
  exact P.sum_mem fun k _ => by rw [map_smul]; exact P.smul_mem _ (h _ (hz k))

#print axioms XuGap.EnergyUnits.spin_member
end EnergyUnits
end XuGap
