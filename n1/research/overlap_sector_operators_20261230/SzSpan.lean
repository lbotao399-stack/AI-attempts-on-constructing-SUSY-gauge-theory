import SzPair

/-!
# Linearity in the moving polynomial and in the fixed ket
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

variable {A B : Module.End ℂ T.U.smooth} {v w b : T.U.smooth}

theorem moving_span (B : Module.End ℂ T.U.smooth) (w : T.U.smooth)
    (h : ∀ l : List (T.L × Test), CompactWord (T := T) l →
      Pair T (word T l) (B T.Ω) w (B (proj T (word T l T.Ω))) F X) :
    ∀ A ∈ localPoly T, Pair T A (B T.Ω) w (B (proj T (A T.Ω))) F X := by
  intro A p
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem y q =>
    obtain ⟨l,c,rfl⟩ := q
    exact h l c
  | zero =>
    have z : proj T 0 = 0 := same (T := T) (v := 0) (fun x => map_zero (T.U.trans x))
    simp [Pair,atPoint,z,tendsto_const_nhds]
  | add a b _ _ i j =>
    unfold Pair at *
    simpa only [atPoint,add_mul,mul_add,LinearMap.add_apply,Submodule.coe_add,plus,
      map_add,inner_add_right] using i.add j
  | smul c a _ i =>
    unfold Pair at *
    simpa only [atPoint,mul_smul_comm,smul_mul_assoc,LinearMap.smul_apply,
      Submodule.coe_smul,scale,map_smul,inner_smul_right] using i.const_mul c

theorem fixed_span (A : Module.End ℂ T.U.smooth) (w : T.U.smooth)
    (h : ∀ m : List (T.L × Test), CompactWord (T := T) m →
      Pair T A (word T m T.Ω) w (word T m (proj T (A T.Ω))) F X) :
    ∀ B ∈ localPoly T, Pair T A (B T.Ω) w (B (proj T (A T.Ω))) F X := by
  intro B p
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem y q =>
    obtain ⟨m,c,rfl⟩ := q
    exact h m c
  | zero => simp [Pair,tendsto_const_nhds]
  | add a b _ _ i j => exact add_pair i j
  | smul c a _ i =>
    unfold Pair at *
    simpa only [LinearMap.smul_apply,Submodule.coe_smul,map_smul,inner_smul_right] using i.const_mul c

#print axioms SectorLimit.moving_span
#print axioms SectorLimit.fixed_span
end SectorLimit
