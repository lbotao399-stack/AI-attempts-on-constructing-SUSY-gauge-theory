import QlRow
import VcEnd

/-!
# On every fixed state a compact polynomial varies into another compact polynomial
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A : Module.End ℂ T.U.smooth}

theorem varied_word (r : Row T A) (l : List (T.L × Test)) (c : CompactWord (T := T) l) :
    ∃ D ∈ localPoly T, ∀ v : T.U.smooth, Fixed T v → A (word T l v) = D v := by
  induction l with
  | nil => exact ⟨0,(localPoly T).zero_mem,r.kills⟩
  | cons a l ih =>
    have k : CompactWord (T := T) l := fun p hp => c p (List.mem_cons_of_mem _ hp)
    have h := c a (List.mem_cons_self ..)
    obtain ⟨D,p,q⟩ := ih k
    obtain ⟨W,j⟩ := r.insert a.1
    have b : word T l ∈ localPoly T := Submodule.subset_span ⟨l,k,rfl⟩
    refine ⟨_, (localPoly T).add_mem (mul_poly (field_poly T (T.par a.1) a.2 h) p)
      (mul_poly (field_poly T W a.2 h) b),?_⟩
    intro v e
    change A (T.field a.1 a.2 (word T l v)) =
      T.field (T.par a.1) a.2 (D v) + T.field W a.2 (word T l v)
    rw [j _ h,q v e]

theorem varied (r : Row T A) {P : Module.End ℂ T.U.smooth} (k : P ∈ localPoly T) :
    ∃ D ∈ localPoly T, ∀ v : T.U.smooth, Fixed T v → A (P v) = D v := by
  unfold localPoly at k
  induction k using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,c,rfl⟩ := hp
    exact varied_word r l c
  | zero => exact ⟨0,(localPoly T).zero_mem,fun v _ => map_zero A⟩
  | add p q _ _ i j =>
    obtain ⟨D,d,m⟩ := i
    obtain ⟨E,e,n⟩ := j
    refine ⟨_,(localPoly T).add_mem d e,fun v h => ?_⟩
    rw [LinearMap.add_apply,map_add,m v h,n v h,LinearMap.add_apply]
  | smul c p _ i =>
    obtain ⟨D,d,m⟩ := i
    refine ⟨_,(localPoly T).smul_mem c d,fun v h => ?_⟩
    rw [LinearMap.smul_apply,map_smul,m v h,LinearMap.smul_apply]

#print axioms ChargeLift.varied_word
#print axioms ChargeLift.varied
end ChargeLift
