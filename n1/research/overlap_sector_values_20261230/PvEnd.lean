import PvList

/-!
# The pointwise product formula in an extreme vacuum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorValue ChiralValues SectorPurity
namespace PureMoments
variable {T : Theory}

theorem factor : FactorClaim := by
  intro T s a n e d t b r
  obtain ⟨E,z,B,D,p,q,j,_,f⟩ := ChiralValues.construct s a d t b r
  have u := (SectorPurity.irreducible s n).1.mp e
  have k : SectorValue.Variations T := ⟨d.star,ChargeLift.kills d,d.variation⟩
  refine ⟨mean T z,B,D,j,mean_eq s p q,?_,?_⟩
  · intro i V
    obtain ⟨x,y⟩ := SectorValue.variation k E p z q i V
    change ⟪(T.Ω : T.H),z (T.δ i V) T.Ω⟫_ℂ = 0 ∧ ⟪(T.Ω : T.H),z (T.δb i V) T.Ω⟫_ℂ = 0
    simp only [x,y,ContinuousLinearMap.zero_apply,inner_zero_right,and_self]
  · intro m V h w v hw hv
    obtain ⟨i,l⟩ := (f V h).2 w v hw hv
    refine ⟨i,fun F aF x hx => ?_⟩
    have y := list_value s a n u p q (List.ofFn V) v hv
    simp only [List.map_ofFn,Function.comp_def] at y
    rw [l F aF x hx,moment,y,inner_smul_right,List.prod_ofFn]

#print axioms PureMoments.factor
end PureMoments
