import PvRead

/-!
# From scalar intertwiners to ordered products on the full fixed space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorValue ChiralValues SectorPurity
namespace PureMoments
variable {T : Theory}

variable {E : T.H → T.U.smooth} {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)}

theorem single_value (s : Seed T) (a : Graded T) (n : ‖(T.Ω : T.H)‖ = 1)
    (u : Scalar T) (p : Projection T E) (q : Values T E z)
    (V : T.L) (v : T.H) (h : Fixed T v) :
    z V v = mean T z V • v := by
  obtain ⟨B,⟨j,_⟩,_⟩ := (SectorValue.algebra s a E p z q V).2.2.2
  obtain ⟨c,rfl⟩ := u _ j.1
  have e : mean T z V = c := by
    change ⟪(T.Ω : T.H),z V T.Ω⟫_ℂ = c
    rw [← j.2 _ s.vacuum_trans,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,inner_smul_right,inner_self_eq_norm_sq_to_K,n]
    simp
  rw [e,← j.2 _ h]
  rfl

theorem list_value (s : Seed T) (a : Graded T) (n : ‖(T.Ω : T.H)‖ = 1)
    (u : Scalar T) (p : Projection T E) (q : Values T E z)
    (l : List T.L) (v : T.H) (h : Fixed T v) :
    (l.map z).prod v = (l.map (mean T z)).prod • v := by
  induction l with
  | nil => simp
  | cons V l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ContinuousLinearMap.mul_apply,
      ih,map_smul,single_value s a n u p q V v h,smul_comm,mul_smul]

#print axioms PureMoments.single_value
#print axioms PureMoments.list_value
end PureMoments
