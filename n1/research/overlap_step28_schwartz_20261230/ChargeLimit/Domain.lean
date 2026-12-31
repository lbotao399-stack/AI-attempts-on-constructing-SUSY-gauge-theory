import ChargeLimit.Step28
import Paper.TargetTests

/-! The domain choice is a construction. Starting with a Wightman
sector on its cyclic Hilbert space, retain just the polynomial domain.
The continued functions, correlations and interaction tests are unchanged. -/
noncomputable section
open Paper Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical
namespace CoreDomain
variable {T : QuantumTheory}

/-- The polarization argument also works for null vectors. Preservation
of the quadratic form on a single null vector would not suffice. -/
lemma injective_lorentz (A : Spin) :
    Function.Injective (Matrix.toEuclideanLin (lorentz A)) := by
  let L := Matrix.toEuclideanLin (lorentz A)
  have hQ (x : X) : lorentzForm (L x) (L x) = lorentzForm x x :=
    Paper.test_lorentz_form A x
  have h0 (x : X) (h : L x = 0) : x = 0 := by
    have hz := hQ x
    rw [h] at hz
    have hp (y : X) : lorentzForm (x+y) (x+y) = lorentzForm y y := by
      have he := hQ (x+y)
      rw [map_add,h,zero_add,hQ] at he
      exact he.symm
    have hb (y : X) : lorentzForm x y = 0 := by
      have he : lorentzForm (x+y) (x+y) =
          lorentzForm x x + lorentzForm y y + 2 * lorentzForm x y := by
        unfold lorentzForm
        rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Pi.add_apply]
        ring
      have hz' : lorentzForm (0:X) (0:X) = 0 := by simp [lorentzForm]
      linarith [hp y]
    ext i
    have hv := hb (EuclideanSpace.single i 1)
    have hm : metric i ≠ 0 := by unfold metric; split <;> norm_num
    simpa [lorentzForm,hm] using hv
  intro x y h
  exact sub_eq_zero.mp (h0 (x-y) (by rw [map_sub]; exact sub_eq_zero.mpr h))

def lorentzEquiv (A : Spin) : X ≃L[ℝ] X :=
  (LinearEquiv.ofInjectiveEndo _ (injective_lorentz A)).toContinuousLinearEquiv

def push (a : X) (A : Spin) (f : Test) : Test :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzEquiv A).symm f).compSubConstCLM ℂ a

lemma push_eval (a : X) (A : Spin) (f : Test) (x : X) :
    push a A f (a + WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) = f x := by
  change f ((lorentzEquiv A).symm (a + lorentzEquiv A x - a)) = _
  rw [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]

variable (W : Kinematics T)

theorem covariance_D (a : X) (A : Spin) (l : Paper.Field) (f : Test) (u : T.domain) :
    act W a A (T.field l f u) =
      ∑ m, covariance A l m • T.field m (push a A f) (act W a A u) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact W.covariant a A l f _ u (act W a A u) (push_eval a A f) rfl

lemma transform_word (a : X) (A : Spin) (w : Word) :
    act W a A (product T w (vacuum W)) ∈ polynomials W := by
  induction w with
  | nil => rw [product,Module.End.one_apply,fixed]; exact vacuum_mem W
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    rw [product,Module.End.mul_apply,covariance_D]
    exact (polynomials W).sum_mem fun m _ =>
      (polynomials W).smul_mem _ (field_mem _ _ ih)

theorem transform (a : X) (A : Spin) {u : T.domain} (hu : u ∈ polynomials W) :
    act W a A u ∈ polynomials W := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact transform_word W _ _ i
  | zero => rw [map_zero]; exact (polynomials W).zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact (polynomials W).add_mem hu hv
  | smul z u _ hu => rw [map_smul]; exact (polynomials W).smul_mem _ hu

def spaceD : Submodule ℂ T.H := (polynomials W).map T.domain.subtype

theorem sub : spaceD W ≤ T.domain := by
  rintro _ ⟨u,_,rfl⟩
  exact u.property

def rawIncl : spaceD W →ₗ[ℂ] T.domain := Submodule.inclusion (sub W)

lemma rawIncl_mem (u : spaceD W) : rawIncl W u ∈ polynomials W := by
  obtain ⟨v,hv,he⟩ := u.property
  exact (show v = rawIncl W u from Subtype.ext he) ▸ hv

lemma embed_mem {v : T.domain} (hv : v ∈ polynomials W) : (v:T.H) ∈ spaceD W :=
  ⟨v,hv,rfl⟩

def model : QuantumTheory where
  H := T.H
  vacuum := T.vacuum
  domain := spaceD W
  field l f := (T.domain.subtype.comp ((T.field l f).comp (rawIncl W))).codRestrict
    (spaceD W) fun u => embed_mem W (field_mem l f (rawIncl_mem W u))
  poincare := T.poincare
  continued := T.continued


def incl : (model W).domain →ₗ[ℂ] T.domain := rawIncl W

lemma incl_mem (u : (model W).domain) : incl W u ∈ polynomials W := rawIncl_mem W u

lemma vacuum_in : (model W).vacuum ∈ (model W).domain := embed_mem W (vacuum_mem W)

lemma incl_field (l : Paper.Field) (f : Test) (u : (model W).domain) :
    incl W ((model W).field l f u) = T.field l f (incl W u) := rfl

lemma incl_product (w : Word) (u : (model W).domain) :
    incl W (product (model W) w u) = product T w (incl W u) := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    rw [product,Module.End.mul_apply,incl_field,ih,product,Module.End.mul_apply]

lemma incl_word (w : Word) (u : (model W).domain) :
    incl W ((model W).word w u) = T.word w (incl W u) := by
  rw [← product_word,← product_word T,incl_product]

lemma word_val (w : Word) (u : (model W).domain) :
    ((model W).word w u : (model W).H) = (T.word w (incl W u):T.H) :=
  congrArg T.domain.subtype (incl_word W w u)

theorem interacting (h : Interacting T) : Interacting (model W) := by
  intro Ω hΩ
  exact h (incl W Ω) hΩ

theorem schwinger {k : ℕ} (l : Fin k → Paper.Field) (f : (Fin k → X) → ℂ) :
    (model W).schwinger l f = T.schwinger l f := rfl

theorem momentum (μ : Fin 4) (u : T.H) :
    (model W).momentum μ u = T.momentum μ u := rfl

theorem prior (W₀ : SectorBase T) : SectorBase (model W) where
  vacuum_mem := vacuum_in W
  cyclic := by
    apply W₀.cyclic.mono
    apply Submodule.span_mono
    rintro x ⟨w,rfl⟩
    exact ⟨w,(word_val W w ⟨_,vacuum_in W⟩).symm⟩
  linear l z f g ψ := Subtype.ext (congrArg T.domain.subtype (W.linear l z f g (incl W ψ)))
  tempered l ψ χ := W₀.tempered l (incl W ψ) (incl W χ)
  adjoint l f g ψ χ h := W.adjoint l f g (incl W ψ) (incl W χ) h
  poincare_one := W.poincare_one
  poincare_mul := W.poincare_mul
  poincare_continuous := W₀.poincare_continuous
  poincare_domain a A ψ hψ := by
    obtain ⟨u,hu,rfl⟩ := hψ
    exact embed_mem W (transform W a A hu)
  momentum_domain μ ψ hψ := W₀.momentum_domain μ ψ (sub W hψ)
  vacuum_invariant := W.vacuum_invariant
  covariant a A l f g ψ χ h he := W.covariant a A l f g (incl W ψ) (incl W χ) h he
  local_ l m f g h ψ := Subtype.ext (congrArg T.domain.subtype
    (W.local_ l m f g h (incl W ψ)))

theorem wightman (W₀ : IsWightman T) : IsWightman (model W) where
  vacuum_unit := W₀.vacuum_unit
  vacuum_unique := W₀.vacuum_unique
  spectrum := W₀.spectrum
  vacuum_mem := (prior W W₀).vacuum_mem
  cyclic := (prior W W₀).cyclic
  linear := (prior W W₀).linear
  tempered := (prior W W₀).tempered
  adjoint := (prior W W₀).adjoint
  poincare_one := (prior W W₀).poincare_one
  poincare_mul := (prior W W₀).poincare_mul
  poincare_continuous := (prior W W₀).poincare_continuous
  poincare_domain := (prior W W₀).poincare_domain
  momentum_domain := (prior W W₀).momentum_domain
  vacuum_invariant := (prior W W₀).vacuum_invariant
  covariant := (prior W W₀).covariant
  local_ := (prior W W₀).local_
  antisymmetric ρ σ α f ψ := Subtype.ext (congrArg T.domain.subtype
    (W₀.antisymmetric ρ σ α f (incl W ψ)))
  analytic := W₀.analytic
  boundary l h := by
    obtain ⟨hi,hb⟩ := W₀.boundary l h
    refine ⟨hi,?_⟩
    rw [word_val]
    exact hb

theorem word_domain (W₀ : SectorBase T) : WordCore (prior W W₀) := by
  let W' := kinBase (prior W W₀)
  have he : (polynomials W').map (incl W) = polynomials W := by
    rw [polynomials,Submodule.map_span,← Set.range_comp,polynomials]
    congr 1
    exact congrArg Set.range (funext fun w => incl_product W w (vacuum W'))
  intro u
  have h := incl_mem W u
  rw [← he] at h
  obtain ⟨v,hv,hvu⟩ := h
  have eq : v = u := Subtype.ext (congrArg T.domain.subtype hvu)
  exact eq ▸ hv

end CoreDomain
end ChargeLimit.Physical
