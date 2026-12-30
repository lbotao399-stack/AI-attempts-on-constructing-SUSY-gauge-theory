import PuDecompose

/-!
# Extremality controls all dominated parts, including zero mass
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

theorem extreme_parts (n : ‖(T.Ω : T.H)‖ = 1) (u : Extreme T) : Parts T := by
  intro F c _ h
  obtain ⟨i,l,b⟩ := unit_value h n
  let r := (F (ident T)).re
  have r0 : F (ident T) = r := Complex.ext rfl i
  have k : 0 < r + 1 := add_pos_of_nonneg_of_pos l zero_lt_one
  have j : 0 < c + 1 - r := sub_pos.mpr (lt_add_of_le_of_pos b zero_lt_one)
  obtain ⟨p,q⟩ := split_pos h
  have o := omega_one n (I := ident T) rfl
  have w := decompose u p q k j
    (by rw [LinearMap.add_apply,o,r0,Complex.ofReal_add,Complex.ofReal_one])
    (by rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,o,r0,
      mul_one,Complex.ofReal_sub])
    (fun A => by
      rw [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
      push_cast
      ring)
  refine ⟨r,l,b,?_⟩
  intro A
  have v := w A
  rw [LinearMap.add_apply,Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul] at v
  exact add_right_cancel v

#print axioms SectorPurity.extreme_parts
end SectorPurity
