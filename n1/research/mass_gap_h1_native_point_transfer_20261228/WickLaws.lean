import D4Bridge.WickCoordinates

/-! Commutation, the product rule and support preservation for the four Wick-rotated derivatives. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000

theorem wick_induction {P : Module.End ℂ SmoothFour → Prop}
    (add : ∀ {a b}, P a → P b → P (a+b)) (sub : ∀ {a b}, P a → P b → P (a-b))
    (smul : ∀ c : ℂ, ∀ {a}, P a → P (c • a))
    (base : ∀ j, P (shapePartial (euclidAxis j))) (i k : Fin 2) :
    P (wickPartial i k) := by
  have h (j : Fin 4) := smul (wickPhase j)⁻¹ (base j)
  unfold wickPartial pauliEntry
  split_ifs
  · exact add (h _) (h _)
  · exact sub (h _) (h _)
  · exact sub (h _) (smul _ (h _))
  · exact add (h _) (smul _ (h _))

theorem wick_symmetric (i j k l : Fin 2) (f : SmoothFour) :
    wickPartial i j (wickPartial k l f) = wickPartial k l (wickPartial i j f) := by
  have a (u : Momentum) :
      shapePartial u (wickPartial k l f) = wickPartial k l (shapePartial u f) := by
    apply wick_induction (P := fun D => shapePartial u (D f) = D (shapePartial u f))
    · intro a b e h; rw [LinearMap.add_apply,map_add,e,h,LinearMap.add_apply]
    · intro a b e h; rw [LinearMap.sub_apply,map_sub,e,h,LinearMap.sub_apply]
    · intro c a e; rw [LinearMap.smul_apply,map_smul,e,LinearMap.smul_apply]
    · intro t; exact shape_commute _ _ _
  apply wick_induction (P := fun D => D (wickPartial k l f) = wickPartial k l (D f))
  · intro a b e h; simp only [LinearMap.add_apply,map_add,e,h]
  · intro a b e h; simp only [LinearMap.sub_apply,map_sub,e,h]
  · intro c a e; simp only [LinearMap.smul_apply,map_smul,e]
  · intro t; exact a _

theorem wick_product (i j : Fin 2) (f g : SmoothFour) :
    wickPartial i j (f*g) = wickPartial i j f * g + f * wickPartial i j g := by
  apply wick_induction (P := fun D => D (f*g) = D f * g + f * D g)
  · intro a b e h; simp only [LinearMap.add_apply,e,h,add_mul,mul_add]; abel
  · intro a b e h; simp only [LinearMap.sub_apply,e,h,sub_mul,mul_sub]; abel
  · intro c a e; simp only [LinearMap.smul_apply,e,smul_add,smul_mul_assoc,mul_smul_comm]
  · intro t; exact shape_leibniz _ _ _

theorem wick_annular {f : SmoothFour} (h : ∀ v, shapePartial v f ∈ fixedAnnulus) (i j : Fin 2) :
    wickPartial i j f ∈ fixedAnnulus := by
  apply wick_induction (P := fun D => D f ∈ fixedAnnulus)
  · exact fun a b => fixedAnnulus.add_mem a b
  · exact fun a b => fixedAnnulus.sub_mem a b
  · intro c a ha; exact fixedAnnulus.smul_mem c ha
  · exact fun k => h _

#print axioms XuGap.NativeSchwartz.wick_induction
#print axioms XuGap.NativeSchwartz.wick_symmetric
#print axioms XuGap.NativeSchwartz.wick_product
#print axioms XuGap.NativeSchwartz.wick_annular
end XuGap.NativeSchwartz
