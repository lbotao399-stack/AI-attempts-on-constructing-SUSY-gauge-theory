import GsAlgebra
import GsRMK

/-!
# The vacuum is separating, hence the representing measure has full support
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorSpectrum
variable {T : Theory}

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ))

variable {μ : Measure X}

omit [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem faithful (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (f : C(X,ℂ)) (h : ∀ᵐ x ∂μ, f x = 0) : f = 0 := by
  let B := g.symm f
  have w := r.2.2 (star B * B)
  rw [map_mul,map_star,show g B = f from g.apply_symm_apply _] at w
  have y : ∫ x, (star f * f) x ∂μ = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero X ℂ)
    filter_upwards [h] with x hx
    rw [ContinuousMap.mul_apply,hx,mul_zero]
  change _ = ⟪(T.Ω : T.H),B.val.adjoint (B.val T.Ω)⟫_ℂ at w
  rw [y,ContinuousLinearMap.adjoint_inner_right] at w
  have d : B.val (T.Ω : T.H) = 0 := inner_self_eq_zero.mp w.symm
  have a : B = 0 := Subtype.ext (MixedVacuum.separating s _ _
    ((b _).mp B.2) ((b _).mp S.zero_mem) d)
  exact (g.apply_symm_apply f).symm.trans ((congrArg g a).trans (map_zero g))

omit [BorelSpace X] in
theorem full_support (s : Seed T) (b : AlgebraOf T S) (r : Readout T g μ)
    (U : Set X) (o : IsOpen U) (n : U.Nonempty) : 0 < μ U := by
  obtain ⟨x,hx⟩ := n
  obtain ⟨f,h,k,_,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := x)) o.isClosed_compl
    (Set.disjoint_left.mpr fun y hy hc => hc ((mem_singleton_iff.mp hy).symm ▸ hx))
  apply pos_iff_ne_zero.mpr
  intro m
  have a : ∀ᵐ y ∂μ, embedReal f y = 0 := by
    filter_upwards [show ∀ᵐ y ∂μ, y ∉ U from ae_iff.mpr (by simpa using m)]
      with y hy
    change (f y : ℂ) = 0
    rw [show f y = 0 from k hy,Complex.ofReal_zero]
  have e : (f x : ℂ) = 0 := ContinuousMap.congr_fun (faithful g s b r _ a) x
  rw [show f x = 1 from h (mem_singleton x),Complex.ofReal_one] at e
  exact one_ne_zero e

#print axioms SectorSpectrum.faithful
#print axioms SectorSpectrum.full_support
end SectorSpectrum
