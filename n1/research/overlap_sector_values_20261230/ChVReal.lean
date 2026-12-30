import ChVStep

/-!
# Arbitrary Schwartz words between arbitrary invariant vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open SectorValue

theorem real_induction (s : Seed T) (d : ChargeLift.Data T) (n : T.a ≠ 0)
    (b : EnergyBound T) {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : Values T E z)
    (l : List (T.L × Test)) (c : ∀ u ∈ l, Chiral T u.1 ∧ Exchange T u.1 u.2) (v : T.H) :
    Closed T ((l.map fun r => T.field r.1 r.2).prod (E v)) ∧
    (E ((l.map fun r => T.field r.1 r.2).prod (E v)) : T.H) =
      (l.map fun r => ∫ x, r.2 x).prod • (l.map fun r => z r.1).prod (E v) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,Module.End.one_apply,ContinuousLinearMap.one_apply,one_smul]
    refine ⟨closed_fixed d (p _).1,?_⟩
    rw [proj_unique p,VacuumCorner.self (fixed_proj _)]
  | cons a l ih =>
    obtain ⟨j,e⟩ := c a (List.mem_cons_self ..)
    obtain ⟨k,m⟩ := ih (fun r hr => c r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,ContinuousLinearMap.mul_apply]
    refine ⟨closed_field d b j _ k,?_⟩
    rw [step s d n p q e k,m,map_smul,smul_smul]

theorem realtime : RealClaim := by
  intro T s g d n b r E p z q l c v
  exact (real_induction s d n b p q l
    (fun u h => ⟨c u h,exchange g d b r (c u h) _⟩) v).2

theorem homogeneous : HomogeneousClaim := by
  intro T s d n b E p z q l c v
  exact (real_induction s d n b p q l
    (fun u h => ⟨(c u h).1,exchange_parity d b (c u h).2 _⟩) v).2

#print axioms ChiralValues.real_induction
#print axioms ChiralValues.realtime
#print axioms ChiralValues.homogeneous
end ChiralValues
