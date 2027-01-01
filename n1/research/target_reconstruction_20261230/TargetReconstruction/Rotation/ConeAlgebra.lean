import TargetReconstruction.Rotation.ConeKernel

/-! # Simultaneous representation by continuous functions and a vector measure -/

namespace TargetReconstruction.Rotation.Cone
open Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

open scoped CompactlySupported
section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
private def cplx (f : C(X, ℝ)) : C(X, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem inner_star (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (f g : C(X, ℂ)) (v w : K) : ⟪v, π (star f * g) w⟫_ℂ = ⟪π f v, π g w⟫_ℂ := by
  rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

theorem exists_measure (π : C(X, ℂ) →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) :
    ∃ m : Measure X, IsFiniteMeasure m ∧ m.Regular ∧ ∀ f : C(X, ℂ), ⟪Ω, π f Ω⟫_ℂ = ∫ x, f x ∂m := by
  let L : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (⟪Ω, π (cplx f.toContinuousMap) Ω⟫_ℂ).re
      map_add' := fun f g => by
        have : cplx (f + g).toContinuousMap = cplx f.toContinuousMap + cplx g.toContinuousMap := by ext x; simp [cplx]
        rw [this, map_add, _root_.add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c f => by
        have : cplx (c • f).toContinuousMap = (c : ℂ) • cplx f.toContinuousMap := by ext x; simp [cplx]
        rw [this, map_smul, _root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]; rfl }
  have pos : ∀ f, 0 ≤ f → 0 ≤ L f := fun f hf => by
    have hf' (x : X) : 0 ≤ f x := hf x
    let g : C(X, ℂ) := cplx ⟨fun x => √(f x), by fun_prop⟩
    have : cplx f.toContinuousMap = star g * g := by
      ext x
      change ((f x : ℝ) : ℂ) = conj ((√(f x) : ℝ) : ℂ) * ((√(f x) : ℝ) : ℂ)
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hf' x)]
    change 0 ≤ (⟪Ω, π (cplx f.toContinuousMap) Ω⟫_ℂ).re
    rw [this, inner_star]
    exact inner_self_nonneg (𝕜 := ℂ)
  let Λ := PositiveLinearMap.mk₀ L pos
  let m := RealRMK.rieszMeasure Λ
  haveI reg : m.Regular := inferInstance
  haveI fin : IsFiniteMeasure m := inferInstance
  have int (f : C(X, ℂ)) : Integrable f m := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have real (f : C(X, ℝ)) : ⟪Ω, π (cplx f) Ω⟫_ℂ = ((∫ x, f x ∂m : ℝ) : ℂ) := by
    have a : ∫ x, f x ∂m = (⟪Ω, π (cplx f) Ω⟫_ℂ).re := RealRMK.integral_rieszMeasure Λ ⟨f, .of_compactSpace _⟩
    have s : star (cplx f) = cplx f := by ext x; exact Complex.conj_ofReal _
    have b : conj ⟪Ω, π (cplx f) Ω⟫_ℂ = ⟪Ω, π (cplx f) Ω⟫_ℂ := by
      have := inner_star π (cplx f) 1 Ω Ω
      rw [mul_one, s, map_one, one_apply_eq_self] at this
      rw [inner_conj_symm, ← this]
    rw [a, Complex.conj_eq_iff_re.1 b]
  refine ⟨m, fin, reg, fun f => ?_⟩
  let u : C(X, ℝ) := ⟨fun x => (f x).re, by fun_prop⟩
  let v : C(X, ℝ) := ⟨fun x => (f x).im, by fun_prop⟩
  have e : f = cplx u + Complex.I • cplx v := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ((f x).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  conv_lhs => rw [e]
  rw [map_add, map_smul, _root_.add_apply, _root_.smul_apply, inner_add_right, inner_smul_right, real, real]
  have := integral_re_add_im (𝕜 := ℂ) (int f)
  rw [← this, mul_comm]; rfl

end
private theorem comm_closure {B : Type*} [CStarAlgebra B] {s : Set B} (b : B) (h : ∀ a ∈ s, b * a = a * b) (h' : ∀ a ∈ s, b * star a = star a * b) :
    ∀ a ∈ (StarAlgebra.adjoin ℂ s).topologicalClosure, b * a = a * b := by
  have cl : IsClosed {a : B | b * a = a * b} := isClosed_eq (by fun_prop) (by fun_prop)
  refine fun a ha => cl.closure_subset_iff.2 (fun a (ha : a ∈ StarAlgebra.adjoin ℂ s) => ?_) ha
  have : b * a = a * b ∧ b * star a = star a * b := by
    induction ha using StarAlgebra.adjoin_induction with
    | mem x hx => exact ⟨h x hx, h' x hx⟩
    | algebraMap r => rw [← algebraMap_star_comm]; exact ⟨(Algebra.commutes _ _).symm, (Algebra.commutes _ _).symm⟩
    | add x y _ _ hx hy => rw [star_add]; exact ⟨by rw [mul_add, add_mul, hx.1, hy.1], by rw [mul_add, add_mul, hx.2, hy.2]⟩
    | mul x y _ _ hx hy =>
      rw [star_mul]
      exact ⟨by rw [← mul_assoc, hx.1, mul_assoc, hy.1, mul_assoc], by rw [← mul_assoc, hy.2, mul_assoc, hx.2, mul_assoc]⟩
    | star x _ hx => rw [star_star]; exact ⟨hx.2, hx.1⟩
  exact this.1

/-- Gelfand's theorem for the closed star algebra of commuting normal elements. -/
theorem exists_gelfand {B : Type} [CStarAlgebra B] (c : S → B) (h : ∀ n m, c n * c m = c m * c n) (h' : ∀ n m, star (c n) * c m = c m * star (c n)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (π : C(X, ℂ) →⋆ₐ[ℂ] B) (γ : S → C(X, ℂ)), (∀ n, π (γ n) = c n) ∧
      ∀ g, ‖π g‖ = ‖g‖ := by
  let S := (StarAlgebra.adjoin ℂ (Set.range c)).topologicalClosure
  have com (b : B) (h1 : ∀ n, b * c n = c n * b) (h2 : ∀ n, b * star (c n) = star (c n) * b) : ∀ a ∈ S, b * a = a * b :=
    comm_closure b (by rintro _ ⟨n, rfl⟩; exact h1 n) (by rintro _ ⟨n, rfl⟩; exact h2 n)
  have mem (n) : c n ∈ S := StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨n, rfl⟩)
  have cS (x : B) (hx : x ∈ S) : ∀ y ∈ S, x * y = y * x := com x (fun n => (com (c n) (h n) (fun m => (h' m n).symm) x hx).symm) fun n =>
    (com (star (c n)) (h' n) (fun m => by rw [← star_mul, ← star_mul, h]) x hx).symm
  haveI : IsClosed (S : Set B) := StarSubalgebra.isClosed_topologicalClosure _
  letI : CommCStarAlgebra S :=
    { (inferInstance : CStarAlgebra S) with
      mul_comm := fun x y => Subtype.ext (cS x x.2 y y.2) }
  let G := gelfandStarTransform S
  refine ⟨WeakDual.characterSpace ℂ S, inferInstance, inferInstance, inferInstance,
    S.subtype.comp (G.symm : _ →⋆ₐ[ℂ] S), fun n => G ⟨c n, mem n⟩,
    fun n => ?_, fun g => StarAlgEquiv.norm_map G.symm g⟩
  change ((G.symm (G ⟨c n, mem n⟩) : S) : B) = c n
  rw [G.symm_apply_apply]

lemma char_nonneg {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    (π : C(X, ℂ) →⋆ₐ[ℂ] B) (iso : ∀ g, ‖π g‖ = ‖g‖)
    (g : C(X, ℂ)) (h : 0 ≤ π g) (x : X) : 0 ≤ (g x).re := by
  let r := ‖π g‖
  have le : π g ≤ algebraMap ℝ B r :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _) h).mp le_rfl
  have bd : ‖algebraMap ℝ B r - π g‖ ≤ r :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _) (sub_nonneg.mpr le)).mpr
      (sub_le_self _ h)
  have e : π ((r : ℂ) • 1 - g) = algebraMap ℝ B r - π g := by
    rw [map_sub, map_smul, map_one, Complex.coe_smul, Algebra.algebraMap_eq_smul_one]
  rw [← e, iso] at bd
  have q := (Complex.re_le_norm _).trans ((((r : ℂ) • (1 : C(X,ℂ)) - g).norm_coe_le_norm x).trans bd)
  simp at q
  linarith

end
end TargetReconstruction.Rotation.Cone
