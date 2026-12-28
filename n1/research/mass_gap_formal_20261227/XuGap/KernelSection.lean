import XuGap.KernelProfile

/-!
# Pointwise charge conjugation and weak unique continuation yield strict positivity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

open Matrix
open scoped ComplexOrder Matrix

variable {ι X K : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {μ : Measure X} {E : X → (ι → ℂ) →ₗ[ℂ] K} {f : X → ℝ}

variable (D : KernelProfile μ E f) (P : KernelPairing ι)

include D in
theorem KernelProfile.commutes
    (c : ∀ z x y, ⟪E z (P.J x), E z (P.J y)⟫_ℂ = ⟪E z y,E z x⟫_ℂ)
    (y : ι → ℂ) :
    profileMatrix μ E f *ᵥ P.J y = P.J (profileMatrix μ E f *ᵥ y) := by
  apply sub_eq_zero.mp
  apply _root_.dotProduct_eq_zero_iff.mp
  intro w
  obtain ⟨x,rfl⟩ : ∃ x, w = star (P.J x) :=
    ⟨P.J (-star w),by rw [P.square,neg_neg,star_star]⟩
  rw [dotProduct_comm,dotProduct_sub,P.flip,star_mulVec,profile_hermitian.eq,
    ← dotProduct_mulVec,D.form,D.form]
  simp only [c,sub_self]

omit [Fintype ι] [DecidableEq ι] in
include D in
theorem KernelProfile.square_integrable (x : ι → ℂ) :
    Integrable (fun z => f z * ‖E z x‖^2) μ := by
  have e := (D.finite x x).re
  simp only [inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,← RCLike.ofReal_mul,
    RCLike.ofReal_re] at e
  convert e using 1
  funext z
  change f z * ‖E z x‖^2 = ((f z:ℂ) * ((‖E z x‖^2:ℝ):ℂ)).re
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

variable [TopologicalSpace X] [μ.IsOpenPosMeasure]

/-- The geometric input on the Dirac kernel. In a possibly twisted
frame only the norm needs to be continuous across changes of chart. -/
structure VisibleSections (E : X → (ι → ℂ) →ₗ[ℂ] K) : Prop where
  regular : ∀ x, Continuous (fun z => ‖E z x‖)
  continuation : ∀ x, ∀ U : Set X, IsOpen U → U.Nonempty →
    (∀ z ∈ U, E z x = 0) → x = 0

include D in
theorem KernelProfile.definite (V : VisibleSections E) (hf : Continuous f)
    (a : ∃ z, 0 < f z) : (profileMatrix μ E f).PosDef := by
  refine ⟨profile_hermitian,fun x hx => ?_⟩
  rw [D.norm_sq,Complex.zero_lt_real,integral_pos_iff_support_of_nonneg
    (fun z => mul_nonneg (D.sign z) (sq_nonneg _)) (D.square_integrable x)]
  have t : IsOpen {z | 0 < f z} := isOpen_lt continuous_const hf
  have e : ∃ z, 0 < f z ∧ E z x ≠ 0 := by
    by_contra! h
    exact hx (V.continuation x _ t a h)
  obtain ⟨z,hz,ne⟩ := e
  have s : Continuous (fun y => f y * ‖E y x‖^2) := hf.mul ((V.regular x).pow 2)
  exact s.isOpen_support.measure_pos μ ⟨z,mul_ne_zero hz.ne'
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))⟩


#print axioms XuGap.KernelProfile.commutes
#print axioms XuGap.KernelProfile.square_integrable
#print axioms XuGap.KernelProfile.definite

end XuGap
