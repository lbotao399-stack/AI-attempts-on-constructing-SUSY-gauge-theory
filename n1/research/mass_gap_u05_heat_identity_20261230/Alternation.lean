import ThermalWords.ExteriorRows

/-! Top words transform by the permutation sign. Repeats vanish in any degree. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {x : Fin N → A}

theorem no_repeats (h : Anti x) {w : Fin k → Fin N} (hw : ¬ Injective w) :
    chain x w = 0 := by
  have e : ¬ Injective (basisRow ∘ w) := fun a => hw (Injective.of_comp a)
  rw [← exterior_chain h,AlternatingMap.map_eq_zero_of_not_injective _ _ e,map_zero]

theorem full_sign (h : Anti x) (π : SlotPerm N) :
    chain x π = orientation π • chain x id := by
  rw [← exterior_chain h,← exterior_chain h,AlternatingMap.map_perm,Function.comp_id]
  have t : orientation π = ((Equiv.Perm.sign π : ℤ) : ℂ) := rfl
  rw [t,Int.cast_smul_eq_zsmul]
  change _ = (Equiv.Perm.sign π : ℤ) • _
  exact map_zsmul _ _ _

theorem overflow (h : Anti x) (w : Fin k → Fin N) (e : N < k) : chain x w = 0 :=
  no_repeats h fun j => by
    have t := Fintype.card_le_of_injective w j
    simp only [Fintype.card_fin] at t
    exact (not_le_of_gt e) t

omit [NormedAlgebra ℂ A] in
theorem append_chain (x : Fin N → A) (w : Fin k → Fin N) (i j : Fin N) :
    chain x (Fin.addCases w ![i,j]) = chain x w * (x i * x j) := by
  unfold chain
  rw [List.ofFn_add,List.prod_append]
  simp [List.ofFn_succ]

#print axioms ThermalWords.no_repeats
#print axioms ThermalWords.full_sign
#print axioms ThermalWords.overflow
#print axioms ThermalWords.append_chain

end ThermalWords
end
