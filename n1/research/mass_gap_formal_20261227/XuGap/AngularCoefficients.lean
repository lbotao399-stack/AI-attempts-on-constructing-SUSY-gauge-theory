import XuGap.CartesianSpan

/-!
# A linear choice of monomial coefficients, allowing arbitrary sphere relations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

attribute [local instance] sphere_compact

variable {d m : ℕ} {f g : AngleTest}

def assembleAngles (d : ℕ) : (AngleIndex d → ℂ) →ₗ[ℂ] cartesianSpan d where
  toFun c := ⟨∑ i, c i • indexedMonomial d i, Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Submodule.coe_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_smul,Finset.smul_sum]

theorem assembleAngles_surjective (d : ℕ) : Function.Surjective (assembleAngles d) := by
  rintro ⟨f,hf⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  exact ⟨c,Subtype.ext hc⟩

theorem angleSection_exists (d : ℕ) :
    ∃ L : cartesianSpan d →ₗ[ℂ] (AngleIndex d → ℂ), (assembleAngles d).comp L = LinearMap.id :=
  (assembleAngles d).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (assembleAngles_surjective d))

def angleSection (d : ℕ) := Classical.choose (angleSection_exists d)

theorem angleSection_sum (f : cartesianSpan d) :
    (∑ i, angleSection d f i • indexedMonomial d i) = f.val := by
  have e := LinearMap.congr_fun (Classical.choose_spec (angleSection_exists d)) f
  exact congrArg Subtype.val e

#print axioms XuGap.assembleAngles_surjective
#print axioms XuGap.angleSection_exists
#print axioms XuGap.angleSection_sum

end XuGap
