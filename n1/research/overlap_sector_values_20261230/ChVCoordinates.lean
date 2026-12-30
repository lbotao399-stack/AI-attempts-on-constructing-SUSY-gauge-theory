import ChVFibers
import VaEnd

/-!
# The spectral moments in any supplied diagonal representation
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
variable {n : ℕ} {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {E : T.H → T.U.smooth} {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)}
    {φ : T.L → Λ → ℂ} {J : T.H → Λ → ℂ} {w : Set Λ → T.H}

theorem diagonal_list (s : Seed T) (g : Graded T) (p : Projection T E)
    (q : Values T E z) (a : Coordinates T μ z φ J w) (l : List T.L) :
    Fixed T ((l.map z).prod T.Ω) ∧
      J ((l.map z).prod T.Ω) =ᵐ[μ] (fun t => (l.map fun U => φ U t).prod) := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil,ContinuousLinearMap.one_apply]
    exact ⟨s.vacuum_trans,a.vacuum⟩
  | cons V l ih =>
    simp only [List.map_cons,List.prod_cons,ContinuousLinearMap.mul_apply]
    refine ⟨(corner_value s g p q V).1 _,?_⟩
    filter_upwards [a.diagonal V _ ih.1,ih.2] with t x y
    exact x.trans (congrArg (φ V t * ·) y)

theorem integral_moment (s : Seed T) (g : Graded T) (p : Projection T E)
    (q : Values T E z) (a : Coordinates T μ z φ J w) (V : Fin n → T.L) :
    Integrable (fun t => ∏ i, φ (V i) t) μ ∧
      ∀ A, MeasurableSet A → ⟪w A,moment T z V T.Ω⟫_ℂ = ∫ t in A, ∏ i, φ (V i) t ∂μ := by
  obtain ⟨k,h⟩ := diagonal_list s g p q a (List.ofFn V)
  simp only [List.map_ofFn,Function.comp_def] at k h
  have m : J (moment T z V T.Ω) =ᵐ[μ] (fun t => ∏ i, φ (V i) t) := by
    filter_upwards [h] with t e
    exact e.trans (List.prod_ofFn)
  refine ⟨(a.integral _ k).congr m,fun A hA => ?_⟩
  rw [(a.indicator A hA).2 (moment T z V T.Ω) k]
  exact integral_congr_ae (ae_restrict_of_ae m)

#print axioms ChiralValues.diagonal_list
#print axioms ChiralValues.integral_moment
end ChiralValues
