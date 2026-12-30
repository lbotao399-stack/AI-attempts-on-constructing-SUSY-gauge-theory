import ChVTerm

/-!
# Exact Euclidean products at every smoothing scale and every time ordering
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
variable {n : ℕ}

theorem grade_even (σ : Equiv.Perm (Fin n)) : grade σ (fun _ => false) = 1 := by
  simp [grade]

theorem even_moment (s : Seed T) (g : Graded T)
    {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : Values T E z) (V : Fin n → T.L) :
    moment T z (fun i => piece T false (V i)) = moment T z V := by
  simp only [moment,even_value s g p q]

theorem ordered_product : OrderedClaim := by
  intro T s g d u b r E p z q B D j n V c x h t v
  have e := term s g d u b r p q j c x t
  have l := grade_moment s g p q V
  have m := even_moment s g p q V
  rw [proj_unique p] at e ⊢
  change project T (ordered T D V x h (proj T v) : T.H) = _
  rw [ordered,LinearMap.sum_apply,Submodule.coe_sum,map_sum]
  rw [Finset.sum_eq_single (fun _ => false)]
  · rw [grade_even,one_smul]
    exact (e _ v).trans (DFunLike.congr_fun m _)
  · intro a _ ha
    rw [LinearMap.smul_apply,Submodule.coe_smul,map_smul]
    change grade (order x) a • (proj T (orderedTerm T D V x h a (proj T v)) : T.H) = _
    rw [e,l a ha,ContinuousLinearMap.zero_apply,smul_zero]
  · intro h'
    exact (h' (Finset.mem_univ _)).elim

#print axioms ChiralValues.grade_even
#print axioms ChiralValues.even_moment
#print axioms ChiralValues.ordered_product
end ChiralValues
