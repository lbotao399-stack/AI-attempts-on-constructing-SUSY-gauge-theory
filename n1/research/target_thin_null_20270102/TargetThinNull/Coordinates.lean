import TargetThinNull.Replace
import TargetThinNull.Linear

/-! Use a fixed set of polynomials at each center and linear coordinates, without positivity or injectivity conditions on their readings. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {V B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {l : ℕ}
  {W : Word V → ℂ} {θ : Word V → Word V} {L : List (Word V)}
  {D : Fin l → SumOf V}

theorem legal_combination (b : Fin l → ℂ) (d : ∀ j, legal L (D j)) :
    legal L (combination b D) := by
  intro w hw t ht
  obtain ⟨E,h₁,h₂⟩ := List.mem_flatten.mp ht
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h₁
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h₂
  exact d j w hw s hs

theorem scalar_combination (b : Fin l → ℂ) (W : Word V → ℂ) (θ : Word V → Word V)
    (D : Fin l → SumOf V) (w s : Word V) :
    TargetThinQuotient.scalar W θ (combination b D) w s =
      ∑ j, b j * TargetThinQuotient.scalar W θ (D j) w s :=
  add_rows (fun v => W (θ s ++ (v ++ w))) b D

theorem from_coordinates (d : ∀ j, legal L (D j)) (a : B →ₗ[ℂ] Fin l → ℂ) :
    TargetThinQuotient.linear W θ L (fun y => combination (a y) D) := by
  have b := fun x => legal_combination (a x) d
  constructor
  · intro x y
    refine ⟨b _,legal_join.mpr ⟨b _,b _⟩,fun w _ s _ => ?_⟩
    simp only [map_add,scalar_combination,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    simp only [TargetThinQuotient.scalar,List.map_append,List.sum_append,combination,
      TargetThinQuotient.scale,List.map_map,List.map_flatten,List.map_ofFn,
      Function.comp_def,List.sum_flatten,List.sum_ofFn,List.sum_map_mul_left,mul_assoc]
  · intro c x
    refine ⟨b _,?_,fun w _ s _ => ?_⟩
    · intro w hw t ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      exact b x w hw z hz
    simp only [map_smul,scalar_combination,Pi.smul_apply,smul_eq_mul,
      mul_assoc,← Finset.mul_sum]
    simp only [TargetThinQuotient.scalar,TargetThinQuotient.scale,List.map_map,
      Function.comp_def,mul_assoc,List.sum_map_mul_left,combination,List.map_flatten,
      List.map_ofFn,List.sum_flatten,List.sum_ofFn,Finset.mul_sum]

end
end TargetThinNull

#print axioms TargetThinNull.legal_combination
#print axioms TargetThinNull.scalar_combination
#print axioms TargetThinNull.from_coordinates
