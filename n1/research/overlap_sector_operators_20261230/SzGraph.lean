import SzCommuting

/-!
# A closed graph for evaluating an adjoint pair along an orbit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

variable {A D : Module.End ℂ T.U.smooth}

def evaluate (A : Module.End ℂ T.U.smooth) (v : T.U.smooth) :
    intertwiners T →ₗ[ℂ] T.H :=
  T.U.smooth.subtype.comp (A.comp (actOn v))

theorem graph (e : IsAdj A D) (v : T.U.smooth) :
    IsClosed ((evaluate A v).graph : Set (intertwiners T × T.H)) := by
  let K := closure (T.U.smooth : Set T.H)
  have h : ((evaluate A v).graph : Set (intertwiners T × T.H)) =
      {x | x.2 ∈ K} ∩ ⋂ w : T.U.smooth,
        {x | ⟪(w : T.H),x.2⟫_ℂ = ⟪(D w : T.H),x.1.val (v : T.H)⟫_ℂ} := by
    ext x
    rw [Set.mem_inter_iff,Set.mem_iInter]
    change x.2 = (A (actOn v x.1) : T.H) ↔ x.2 ∈ K ∧
      ∀ w : T.U.smooth, ⟪(w : T.H),x.2⟫_ℂ = ⟪(D w : T.H),x.1.val (v : T.H)⟫_ℂ
    constructor
    · intro p
      rw [p]
      exact ⟨subset_closure (A (actOn v x.1)).property,fun w => e _ w⟩
    · rintro ⟨p,q⟩
      let y := A (actOn v x.1)
      have t : K ⊆ {u : T.H | ⟪u,x.2⟫_ℂ = ⟪u,(y : T.H)⟫_ℂ} := by
        apply closure_minimal _ (isClosed_eq (by fun_prop) (by fun_prop))
        intro u hu
        exact (q ⟨u,hu⟩).trans (e (actOn v x.1) ⟨u,hu⟩).symm
      have r : ⟪x.2,x.2⟫_ℂ = ⟪x.2,(y : T.H)⟫_ℂ := t p
      have j : ⟪(y : T.H),x.2⟫_ℂ = ⟪(y : T.H),(y : T.H)⟫_ℂ := t (subset_closure y.property)
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      change ⟪x.2-(y : T.H),x.2-(y : T.H)⟫_ℂ = 0
      rw [inner_sub_left,inner_sub_right,inner_sub_right,r,j,sub_self,sub_self,sub_self]
  rw [h]
  refine (isClosed_closure.preimage continuous_snd).inter (isClosed_iInter fun w => ?_)
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem continuous_evaluate (e : IsAdj A D) (v : T.U.smooth) :
    Continuous (evaluate A v) := by
  letI : CompleteSpace (intertwiners T) := (closed_intertwiners T).completeSpace_coe
  exact LinearMap.continuous_of_isClosed_graph _ (graph e v)

#print axioms SectorLimit.evaluate
#print axioms SectorLimit.graph
#print axioms SectorLimit.continuous_evaluate
end SectorLimit
