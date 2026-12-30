import VcEnd

/-!
# Normality of translations and the invariant projection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace LorentzCorner
variable {T : Theory}

theorem stable {v : T.H} (p : Fixed T v) (A : SL2) : Fixed T (T.U.lor A v) := by
  intro x
  apply (T.U.lor A⁻¹).injective
  rw [T.U.covariant]
  have inv : T.U.lor A⁻¹ (T.U.lor A v) = v := by simp
  rw [inv,p]

theorem projection (T : Theory) (A : SL2) (v : T.H) :
    T.U.lor A (proj T v) = (proj T (T.U.lor A v) : T.H) := by
  refine fixed_eq (stable (fixed_proj v) A) (fixed_proj _) ?_
  intro w h
  rw [test_proj h,← (T.U.lor A⁻¹).inner_map_map,← (T.U.lor A⁻¹).inner_map_map w (T.U.lor A v)]
  have inv (u : T.H) : T.U.lor A⁻¹ (T.U.lor A u) = u := by simp
  rw [inv,inv,test_proj (stable h A⁻¹)]

def block (T : Theory) (A : SL2) : T.H →L[ℂ] T.H :=
  (T.U.lor A).toContinuousLinearEquiv.toContinuousLinearMap.comp (project T)

theorem block_eval (T : Theory) (A : SL2) (v : T.H) :
    block T A v = T.U.lor A (proj T v) := rfl

theorem supported (T : Theory) (A : SL2) : Supported T (block T A) := by
  refine ⟨fun v => stable (fixed_proj v) A,?_⟩
  intro v
  have e : (block T A).adjoint v = (proj T (T.U.lor A⁻¹ v) : T.H) := by
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right,proj_adj,block_eval,
      ← (T.U.lor A⁻¹).inner_map_map (T.U.lor A (proj T w)) v]
    simp
  rw [e]
  exact fixed_proj _

#print axioms LorentzCorner.stable
#print axioms LorentzCorner.projection
#print axioms LorentzCorner.block
#print axioms LorentzCorner.block_eval
#print axioms LorentzCorner.supported
end LorentzCorner
