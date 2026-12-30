import GnLift
import GsSquare

/-!
# Detect a negative spectral value by its own negative part
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}
variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
variable {X : Type} [TopologicalSpace X] {g : S ≃⋆ₐ[ℂ] C(X,ℂ)}
variable {E : T.H → T.U.smooth}

theorem negative_part (z : ℂ) (h : conj z = z) :
    let q := (max 0 (-z.re) : ℝ)
    (q:ℂ) * z = -(conj (q:ℂ) * (q:ℂ)) := by
  have k : (z.re:ℂ) = z := Complex.ext rfl (Complex.conj_eq_iff_im.mp h).symm
  dsimp only
  rw [Complex.conj_ofReal]
  rcases le_total 0 (-z.re) with p | p
  · rw [max_eq_right p,Complex.ofReal_neg,k]
    ring
  · rw [max_eq_left p,Complex.ofReal_zero,zero_mul,zero_mul,neg_zero]

theorem nonnegative (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (s : Seed T) (b : AlgebraOf T S)
    (Z : S) (h : star Z = Z) (p : ∀ f : C(X,ℝ), (∀ x, 0 ≤ f x) →
      0 ≤ (⟪(T.Ω : T.H),(g.symm (embedReal f) * Z).val T.Ω⟫_ℂ).re) :
    ∀ x, (g Z x).im = 0 ∧ 0 ≤ (g Z x).re := by
  have a (x : X) : conj (g Z x) = g Z x := by
    change star (g Z) x = _
    rw [← map_star,h]
  let f : C(X,ℝ) := ⟨fun x => max 0 (-(g Z x).re),by fun_prop⟩
  let B := g.symm (embedReal f)
  have e : B * Z = -(star B * B) := by
    apply g.injective
    change g (B * Z) = g (-(star B * B))
    rw [map_mul,map_neg,map_mul,map_star,show g B = embedReal f from g.apply_symm_apply _]
    exact ContinuousMap.ext fun x => negative_part _ (a x)
  have r : 0 ≤ (⟪(T.Ω : T.H),(B * Z).val T.Ω⟫_ℂ).re := p f fun x => le_max_left _ _
  rw [e] at r
  change 0 ≤ (⟪(T.Ω : T.H),-B.val.adjoint (B.val T.Ω)⟫_ℂ).re at r
  rw [inner_neg_right,Complex.neg_re,ContinuousLinearMap.adjoint_inner_right,
    ← RCLike.re_eq_complex_re,inner_self_eq_norm_sq] at r
  have u : B.val T.Ω = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (B.val T.Ω)])
  have k : B = 0 := equal_on_vacuum s b _ _ u
  have y : embedReal f = 0 := (g.apply_symm_apply _).symm.trans
    ((congrArg g k).trans (map_zero g))
  intro x
  refine ⟨Complex.conj_eq_iff_im.mp (a x),?_⟩
  have m : (f x:ℂ) = 0 := ContinuousMap.congr_fun y x
  have n : max 0 (-(g Z x).re) = 0 := Complex.ofReal_eq_zero.mp m
  exact neg_nonpos.mp ((le_max_right _ _).trans_eq n)

#print axioms SectorGNS.negative_part
#print axioms SectorGNS.nonnegative
end SectorGNS
