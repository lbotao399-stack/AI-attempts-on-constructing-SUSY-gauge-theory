import LapForm

/-!
# The compressed shift is symmetric and positive even when the grid is singular
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} [Finite ι]

theorem compress (f g w : ι → H)
    (s : ∀ i j, ⟪g i,f j⟫_ℂ = ⟪f i,g j⟫_ℂ)
    (p : ∀ i j, ⟪g i,f j⟫_ℂ = ⟪w i,w j⟫_ℂ) :
    ∃ A : Module.End ℂ (LinearMap.range (draw f)), A.IsSymmetric ∧
      (∀ x, 0 ≤ (⟪A x,x⟫_ℂ).re) ∧
      ∀ x y, draw g x = draw f y → A ((draw f).rangeRestrict x) = (draw f).rangeRestrict y := by
  let K := LinearMap.range (draw f)
  letI : FiniteDimensional ℂ K := finite_range f
  obtain ⟨L,h⟩ := (draw f).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict (draw f))
  have e (x : K) : draw f (L x) = x := congrArg Subtype.val (LinearMap.congr_fun h x)
  let A : Module.End ℂ K :=
    K.orthogonalProjection.toLinearMap.comp ((draw g).comp L)
  have left (x y : K) : ⟪A x,y⟫_ℂ = ⟪draw g (L x),(y : H)⟫_ℂ :=
    K.inner_orthogonalProjection_eq_of_mem_right _ _
  have right (x y : K) : ⟪x,A y⟫_ℂ = ⟪(x : H),draw g (L y)⟫_ℂ :=
    K.inner_orthogonalProjection_eq_of_mem_left _ _
  have sym : A.IsSymmetric := by
    intro x y
    rw [left,right]
    simpa only [e] using lift g f f g s (L x) (L y)
  refine ⟨A,sym,?_,?_⟩
  · intro x
    have b := lift g f w w p (L x) (L x)
    rw [e] at b
    rw [left,b]
    exact inner_self_nonneg (𝕜 := ℂ)
  · intro x y j
    apply ext_inner_right ℂ
    intro z
    rw [sym,right]
    change ⟪draw f x,draw g (L z)⟫_ℂ = ⟪draw f y,(z : H)⟫_ℂ
    rw [← lift g f f g s x (L z),j,e]

#print axioms LocalHankel.compress
end LocalHankel
