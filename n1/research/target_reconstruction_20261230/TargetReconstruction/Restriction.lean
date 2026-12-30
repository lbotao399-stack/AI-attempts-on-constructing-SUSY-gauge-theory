import TargetReconstruction.Statements
import Paper.TargetTests

/-!
# Restriction of a theory to fewer labels

Proof of `TargetReconstruction.Restriction`. Let `D₀` be the span of the words of the fields with labels in the image of `j`, applied to the vacuum. The
fields map `D₀` into itself by definition, and the Poincaré group does so by covariance. The restricted theory lives on the closure
of `D₀` and has the domain `D₀`. The clauses of `Wightman` follow from the inclusion `i`, which is isometric and commutes with everything
(`Inclusion`).
-/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section
namespace Restrict

/-! ## 1. Moved test functions -/

/-- A vector is determined by its hermitian matrix. -/
lemma hat_injective : Function.Injective hat := by
  intro x y h
  have e (k l : Fin 2) : hat x k l = hat y k l := by rw [h]
  have a := congrArg Complex.re (e 0 0)
  have b := congrArg Complex.re (e 1 1)
  have c := congrArg Complex.re (e 0 1)
  have d := congrArg Complex.im (e 0 1)
  simp [hat,Fin.sum_univ_four,sigma,pauli,metric] at a b c d
  funext μ
  fin_cases μ
  · change x 0 = y 0; linarith
  · change x 1 = y 1; linarith
  · change x 2 = y 2; linarith
  · change x 3 = y 3; linarith

/-- The Lorentz transformation of `A⁻¹` is a right inverse of that of `A`. -/
lemma lorentz_cancel (A : SL2) (x : Fin 4 → ℝ) : lorentz A *ᵥ (lorentz A⁻¹ *ᵥ x) = x := by
  apply hat_injective
  have h : A.val * (A⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have h' : (A⁻¹).valᴴ * A.valᴴ = 1 := by rw [← conjTranspose_mul,h,conjTranspose_one]
  rw [test_lorentz,test_lorentz]
  calc A.val * ((A⁻¹).val * hat x * (A⁻¹).valᴴ) * A.valᴴ = (A.val * (A⁻¹).val) * hat x * ((A⁻¹).valᴴ * A.valᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = hat x := by rw [h,h',Matrix.one_mul,Matrix.mul_one]

/-- The Lorentz transformation of `A⁻¹` is a left inverse of that of `A`. -/
lemma lorentz_cancel' (A : SL2) (x : Fin 4 → ℝ) : lorentz A⁻¹ *ᵥ (lorentz A *ᵥ x) = x := by
  simpa using lorentz_cancel A⁻¹ x

/-- The Lorentz transformation of `A` as an equivalence of space-time. -/
def lorentzEquiv (A : SL2) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)
      invFun := fun x => WithLp.toLp 2 (lorentz A⁻¹ *ᵥ x.ofLp)
      map_add' := fun x y => congrArg (WithLp.toLp 2) (Matrix.mulVec_add _ x.ofLp y.ofLp)
      map_smul' := fun r x => congrArg (WithLp.toLp 2) (Matrix.mulVec_smul _ r x.ofLp)
      left_inv := fun x => congrArg (WithLp.toLp 2) (lorentz_cancel' A x.ofLp)
      right_inv := fun x => congrArg (WithLp.toLp 2) (lorentz_cancel A x.ofLp) }

lemma lorentzEquiv_apply (A : SL2) (x : Space) : lorentzEquiv A x = WithLp.toLp 2 (lorentz A *ᵥ x.ofLp) := rfl

/-- For each test function there is the one that is moved by a Poincaré transformation. -/
lemma exists_moved (a : Space) (A : SL2) (f : Test) : ∃ g : Test, ∀ x : Space, g (a + WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) = f x := by
  refine ⟨SchwartzMap.compSubConstCLM ℂ a (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lorentzEquiv A).symm f),fun x => ?_⟩
  rw [← lorentzEquiv_apply,SchwartzMap.compSubConstCLM_apply,add_sub_cancel_left]
  exact congrArg f ((lorentzEquiv A).symm_apply_apply x)

/-- Each element of `SL(2,ℂ)` has a complex conjugate. -/
lemma exists_conj (A : SL2) : ∃ B : SL2, IsConj A B := ⟨SpecialLinearGroup.map (starRingEnd ℂ) A,rfl⟩

/-- The adjoint of an isometric inclusion is a left inverse. -/
lemma adjoint_apply {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (i : H' →ₗᵢ[ℂ] H) (ψ : H') : ContinuousLinearMap.adjoint i.toContinuousLinearMap (i ψ) = ψ := by
  refine ext_inner_left ℂ fun χ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact i.inner_map_map χ ψ

/-- An isometric equivalence that maps a subspace into itself maps its closure into itself. -/
lemma closure_mem {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H} (U : H ≃ₗᵢ[ℂ] H) (h : ∀ ψ ∈ D, U ψ ∈ D) :
    ∀ ψ ∈ D.topologicalClosure, U ψ ∈ D.topologicalClosure :=
  fun _ hψ => map_mem_closure U.continuous hψ h

/-! ## 2. The invariant subspace -/

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {o : Ops V} {o' : Ops V'} {j : V' →ₗ[ℂ] V} {T : Theory V}

/-- The word of `T` that belongs to a word in the smaller set of labels. -/
abbrev push (j : V' →ₗ[ℂ] V) (w : List (V' × Test)) : List (V × Test) := w.map fun e => (j e.1,e.2)

/-- The span of the words with labels in the image of `j`. -/
def core (j : V' →ₗ[ℂ] V) (T : Theory V) (Ω : T.domain) : Submodule ℂ T.H :=
  Submodule.span ℂ {ψ : T.H | ∃ w : List (V' × Test), ψ = T.word (push j w) Ω}

variable {Ω : T.domain}

lemma word_mem (w : List (V' × Test)) : (T.word (push j w) Ω : T.H) ∈ core j T Ω := Submodule.subset_span ⟨w,rfl⟩

lemma vacuum_mem : (Ω : T.H) ∈ core j T Ω := word_mem (j:=j) (Ω:=Ω) []

lemma core_le : core j T Ω ≤ T.domain := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w,rfl⟩
  exact (T.word (push j w) Ω).2

/-- The fields with labels in the image of `j` map the span into itself. -/
lemma field_mem (v : V') (f : Test) (ψ : T.domain) (h : (ψ:T.H) ∈ core j T Ω) : (T.field (j v) f ψ : T.H) ∈ core j T Ω := by
  have key : ∀ x ∈ core j T Ω, ∀ hx : x ∈ T.domain, (T.field (j v) f ⟨x,hx⟩ : T.H) ∈ core j T Ω := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨w,rfl⟩ := h
      intro _
      exact word_mem (j:=j) (Ω:=Ω) ((v,f)::w)
    | zero =>
      intro h0
      have e : (⟨0,h0⟩ : T.domain) = 0 := rfl
      rw [e,map_zero]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      intro h0
      have e : (⟨x+y,h0⟩ : T.domain) = ⟨x,core_le hx⟩ + ⟨y,core_le hy⟩ := rfl
      rw [e,map_add]; exact Submodule.add_mem _ (ihx _) (ihy _)
    | smul z x hx ih =>
      intro h0
      have e : (⟨z•x,h0⟩ : T.domain) = z • ⟨x,core_le hx⟩ := rfl
      rw [e,map_smul]; exact Submodule.smul_mem _ _ (ih _)
  exact key ψ h ψ.2

/-- The Poincaré group maps the span into itself. -/
lemma poincare_mem (hrot : ∀ g v, j (o'.rot g v) = o.rot g (j v)) (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) (a : Space) (A : SL2)
    (ψ : T.H) (h : ψ ∈ core j T Ω) : T.poincare a A ψ ∈ core j T Ω := by
  obtain ⟨B,hB⟩ := exists_conj A
  have words : ∀ w : List (V' × Test), T.poincare a A (T.word (push j w) Ω) ∈ core j T Ω := by
    intro w
    induction w with
    | nil =>
      have e : T.poincare a A (T.word (push j []) Ω) = Ω := by
        change T.poincare a A (Ω:T.H) = Ω
        rw [hΩ,W.vacuum_invariant]
      rw [e]; exact vacuum_mem
    | cons e w ih =>
      obtain ⟨g,hg⟩ := exists_moved a A e.2
      have c := W.covariant a A B (j e.1) e.2 g (T.word (push j w) Ω) ⟨_,W.poincare_domain a A _ (T.word (push j w) Ω).2⟩ hB hg rfl
      change T.poincare a A (T.field (j e.1) e.2 (T.word (push j w) Ω)) ∈ _
      rw [c,← hrot]
      exact field_mem _ _ _ ih
  have l : core j T Ω ≤ (core j T Ω).comap (T.poincare a A).toLinearEquiv.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w,rfl⟩
    exact words w
  exact l h

/-- The inverse of a Poincaré transformation is a Poincaré transformation. -/
lemma poincare_symm (W : Wightman o T) (a : Space) (A : SL2) : ∃ b, (T.poincare a A).symm = T.poincare b A⁻¹ := by
  refine ⟨WithLp.toLp 2 (lorentz A⁻¹ *ᵥ (-a).ofLp),?_⟩
  have h := W.poincare_mul a (WithLp.toLp 2 (lorentz A⁻¹ *ᵥ (-a).ofLp)) A A⁻¹
  have e : a + WithLp.toLp 2 (lorentz A *ᵥ (WithLp.toLp 2 (lorentz A⁻¹ *ᵥ (-a).ofLp) : Space).ofLp) = 0 := by
    have c : (WithLp.toLp 2 (lorentz A *ᵥ (lorentz A⁻¹ *ᵥ (-a).ofLp)) : Space) = -a := congrArg (WithLp.toLp 2) (lorentz_cancel A _)
    exact (congrArg (a + ·) c).trans (add_neg_cancel a)
  rw [e,mul_inv_cancel,W.poincare_one] at h
  ext ψ
  apply (T.poincare a A).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact DFunLike.congr_fun h ψ

/-! ## 3. The restricted theory -/

/-- An isometric equivalence restricted to an invariant subspace. -/
def restrictEquiv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : Submodule ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    (h : ∀ ψ ∈ K, U ψ ∈ K) (h' : ∀ ψ ∈ K, U.symm ψ ∈ K) : K ≃ₗᵢ[ℂ] K where
  toFun ψ := ⟨U ψ,h ψ ψ.2⟩
  invFun ψ := ⟨U.symm ψ,h' ψ ψ.2⟩
  map_add' _ _ := Subtype.ext (map_add U _ _)
  map_smul' _ _ := Subtype.ext (map_smul U _ _)
  left_inv _ := Subtype.ext (U.symm_apply_apply _)
  right_inv _ := Subtype.ext (U.apply_symm_apply _)
  norm_map' ψ := U.norm_map ψ

/-- A field with a label in the image of `j`, restricted to the span. -/
def restrictField (j : V' →ₗ[ℂ] V) (T : Theory V) (Ω : T.domain) (v : V') (f : Test) :
    (core j T Ω).comap (core j T Ω).topologicalClosure.subtype →ₗ[ℂ] (core j T Ω).comap (core j T Ω).topologicalClosure.subtype where
  toFun ψ := ⟨⟨T.field (j v) f ⟨ψ.1.1,core_le ψ.2⟩,(core j T Ω).le_topologicalClosure (field_mem v f _ ψ.2)⟩,field_mem v f _ ψ.2⟩
  map_add' ψ χ := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (Subtype.val : T.domain → T.H) ((T.field (j v) f).map_add ⟨ψ.1.1,core_le ψ.2⟩ ⟨χ.1.1,core_le χ.2⟩)
  map_smul' z ψ := by
    apply Subtype.ext; apply Subtype.ext
    exact congrArg (Subtype.val : T.domain → T.H) ((T.field (j v) f).map_smul z ⟨ψ.1.1,core_le ψ.2⟩)

/-- The theory of the fields with labels in the image of `j`, on the closure of the span of their words. -/
def theory (j : V' →ₗ[ℂ] V) (T : Theory V) (Ω : T.domain)
    (hU : ∀ a A, ∀ ψ ∈ (core j T Ω).topologicalClosure, T.poincare a A ψ ∈ (core j T Ω).topologicalClosure)
    (hU' : ∀ a A, ∀ ψ ∈ (core j T Ω).topologicalClosure, (T.poincare a A).symm ψ ∈ (core j T Ω).topologicalClosure) : Theory V' where
  H := (core j T Ω).topologicalClosure
  vacuum := ⟨Ω,(core j T Ω).le_topologicalClosure vacuum_mem⟩
  domain := (core j T Ω).comap (core j T Ω).topologicalClosure.subtype
  field := restrictField j T Ω
  poincare a A := restrictEquiv _ (T.poincare a A) (hU a A) (hU' a A)
  continued v z := T.continued (fun n => j (v n)) z

/-- `T'` is the restriction of `T` along the labels `j` and the inclusion `i`. -/
structure Inclusion (j : V' →ₗ[ℂ] V) (T : Theory V) (Ω : T.domain) (T' : Theory V') (i : T'.H →ₗᵢ[ℂ] T.H) : Prop where
  vacuum : i T'.vacuum = Ω
  domain : ∀ ψ, ψ ∈ T'.domain ↔ i ψ ∈ core j T Ω
  range : ∀ ψ ∈ core j T Ω, ∃ ψ', i ψ' = ψ
  dense : Dense (T'.domain : Set T'.H)
  field : ∀ v f (ψ' : T'.domain) (ψ : T.domain), i ψ' = ψ → i (T'.field v f ψ') = T.field (j v) f ψ
  poincare : ∀ a A ψ, i (T'.poincare a A ψ) = T.poincare a A (i ψ)
  continued : ∀ {k : ℕ} (v : Fin k → V') z, T'.continued v z = T.continued (fun n => j (v n)) z

/-- The restricted theory exists. -/
lemma exists_inclusion (hrot : ∀ g v, j (o'.rot g v) = o.rot g (j v)) (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) :
    ∃ (T' : Theory V') (i : T'.H →ₗᵢ[ℂ] T.H), Inclusion j T Ω T' i := by
  have hU (a : Space) (A : SL2) := closure_mem (T.poincare a A) (poincare_mem (o':=o') hrot W hΩ a A)
  have hU' (a : Space) (A : SL2) : ∀ ψ ∈ (core j T Ω).topologicalClosure, (T.poincare a A).symm ψ ∈ (core j T Ω).topologicalClosure := by
    obtain ⟨b,hb⟩ := poincare_symm W a A
    rw [hb]; exact hU b A⁻¹
  refine ⟨theory j T Ω hU hU',(core j T Ω).topologicalClosure.subtypeₗᵢ,?_⟩
  exact
    { vacuum := rfl
      domain := fun _ => Iff.rfl
      range := fun ψ h => ⟨⟨ψ,(core j T Ω).le_topologicalClosure h⟩,rfl⟩
      dense := by
        refine Subtype.dense_iff.mpr fun ψ hψ => ?_
        refine closure_mono ?_ hψ
        exact fun χ hχ => ⟨⟨χ,(core j T Ω).le_topologicalClosure hχ⟩,hχ,rfl⟩
      field := fun v f ψ' ψ h => by
        have e : ψ = ⟨ψ'.1.1,core_le ψ'.2⟩ := Subtype.ext h.symm
        rw [e]; rfl
      poincare := fun _ _ _ => rfl
      continued := fun _ _ => rfl }

/-! ## 4. The clauses -/

namespace Inclusion
variable {T' : Theory V'} {i : T'.H →ₗᵢ[ℂ] T.H} (R : Inclusion j T Ω T' i)
include R

/-- A vector of the restricted domain as a vector of the domain of `T`. -/
def up (R : Inclusion j T Ω T' i) (ψ : T'.domain) : T.domain := ⟨i ψ,core_le ((R.domain ψ).mp ψ.2)⟩

lemma up_field (v : V') (f : Test) (ψ : T'.domain) : R.up (T'.field v f ψ) = T.field (j v) f (R.up ψ) :=
  Subtype.ext (R.field v f ψ (R.up ψ) rfl)

omit R in
lemma up_injective (R : Inclusion j T Ω T' i) : Function.Injective R.up :=
  fun _ _ h => Subtype.ext (i.injective (congrArg Subtype.val h))

lemma up_word (w : List (V' × Test)) (ψ : T'.domain) : R.up (T'.word w ψ) = T.word (push j w) (R.up ψ) := by
  induction w with
  | nil => rfl
  | cons e w ih => exact (R.up_field e.1 e.2 (T'.word w ψ)).trans (congrArg (T.field (j e.1) e.2) ih)

lemma vacuum_mem : T'.vacuum ∈ T'.domain := (R.domain _).mpr (by rw [R.vacuum]; exact Restrict.vacuum_mem)

lemma up_vacuum : R.up ⟨T'.vacuum,R.vacuum_mem⟩ = Ω := Subtype.ext R.vacuum

lemma map_domain : T'.domain.map i.toLinearMap = core j T Ω := by
  ext ψ
  constructor
  · rintro ⟨χ,hχ,rfl⟩; exact (R.domain χ).mp hχ
  · intro h
    obtain ⟨χ,rfl⟩ := R.range ψ h
    exact ⟨χ,(R.domain χ).mpr h,rfl⟩

/-- The restricted domain is the span of the words of the restricted fields. -/
lemma domain_eq : Submodule.span ℂ {ψ : T'.H | ∃ w, ψ = T'.word w ⟨T'.vacuum,R.vacuum_mem⟩} = T'.domain := by
  apply Submodule.map_injective_of_injective (f:=i.toLinearMap) i.injective
  rw [R.map_domain,Submodule.map_span]
  refine congrArg (Submodule.span ℂ) (Set.ext fun ψ => ?_)
  have e (w : List (V' × Test)) : i (T'.word w ⟨T'.vacuum,R.vacuum_mem⟩) = T.word (push j w) Ω := by
    have h := congrArg Subtype.val (R.up_word w ⟨T'.vacuum,R.vacuum_mem⟩)
    rwa [R.up_vacuum] at h
  constructor
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩; exact ⟨w,e w⟩
  · rintro ⟨w,rfl⟩; exact ⟨_,⟨w,rfl⟩,e w⟩

lemma cyclic : Dense (Submodule.span ℂ {ψ : T'.H | ∃ w, ψ = T'.word w ⟨T'.vacuum,R.vacuum_mem⟩} : Set T'.H) := by
  rw [R.domain_eq]; exact R.dense

lemma momentum_domain (W : Wightman o T) (μ : Fin 4) (ψ : T'.H) (h : ψ ∈ T'.domain) :
    DifferentiableAt ℝ (fun t : ℝ => T'.poincare (t • EuclideanSpace.single μ 1) 1 ψ) 0 := by
  have d := W.momentum_domain μ (i ψ) (core_le ((R.domain ψ).mp h))
  have c := ((ContinuousLinearMap.adjoint i.toContinuousLinearMap).restrictScalars ℝ).differentiableAt.comp (0:ℝ) d
  refine c.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  change _ = ContinuousLinearMap.adjoint i.toContinuousLinearMap (T.poincare _ 1 (i ψ))
  rw [← R.poincare,adjoint_apply]

lemma spectrum (W : Wightman o T) : ForwardCone fun a => T'.poincare a 1 := by
  intro f hf ψ
  apply i.injective
  rw [map_zero,← i.integral_comp_comm]
  simp only [map_smul,R.poincare]
  exact W.spectrum f hf (i ψ)

lemma poincare_continuous (W : Wightman o T) (ψ : T'.H) : Continuous fun p : Space × SL2 => T'.poincare p.1 p.2 ψ := by
  refine i.isometry.isEmbedding.continuous_iff.mpr ?_
  exact (W.poincare_continuous (i ψ)).congr fun p => (R.poincare p.1 p.2 ψ).symm

lemma covariant (hrot : ∀ g v, j (o'.rot g v) = o.rot g (j v)) (W : Wightman o T) (a : Space) (A B : SL2) (v : V') (f g : Test)
    (ψ χ : T'.domain) (hB : IsConj A B) (hg : ∀ x : Space, g (a + WithLp.toLp 2 (lorentz A *ᵥ x.ofLp)) = f x) (h : T'.poincare a A ψ = χ) :
    T'.poincare a A (T'.field v f ψ) = T'.field (o'.rot (A,B) v) g χ := by
  apply i.injective
  rw [R.poincare,R.field v f ψ (R.up ψ) rfl,R.field (o'.rot (A,B) v) g χ (R.up χ) rfl,hrot]
  refine W.covariant a A B (j v) f g (R.up ψ) (R.up χ) hB hg ?_
  change T.poincare a A (i ψ) = i χ
  rw [← R.poincare,h]

lemma boundary (W : Wightman o T) (hΩ : (Ω:T.H) = T.vacuum) {k : ℕ} (v : Fin k → V') (h : Fin k → Test) :
    (∀ ε > 0, Integrable fun x : Fin k → Space => (∏ n, h n (x n)) * T'.continued v (shifted ε x)) ∧
    Tendsto (fun ε => ∫ x : Fin k → Space, (∏ n, h n (x n)) * T'.continued v (shifted ε x)) (𝓝[>] 0)
      (𝓝 ⟪T'.vacuum, T'.word (List.ofFn fun n => (v n,h n)) ⟨T'.vacuum,R.vacuum_mem⟩⟫_ℂ) := by
  obtain rfl : Ω = ⟨T.vacuum,W.vacuum_mem⟩ := Subtype.ext hΩ
  have b := W.boundary (fun n => j (v n)) h
  have e : ⟪T'.vacuum, (T'.word (List.ofFn fun n => (v n,h n)) ⟨T'.vacuum,R.vacuum_mem⟩ : T'.H)⟫_ℂ =
      ⟪T.vacuum, (T.word (List.ofFn fun n => (j (v n),h n)) ⟨T.vacuum,W.vacuum_mem⟩ : T.H)⟫_ℂ := by
    have u := congrArg Subtype.val (R.up_word (List.ofFn fun n => (v n,h n)) ⟨T'.vacuum,R.vacuum_mem⟩)
    have p : push j (List.ofFn fun n => (v n,h n)) = List.ofFn fun n => (j (v n),h n) := List.map_ofFn ..
    rw [R.up_vacuum,p] at u
    rw [← i.inner_map_map,R.vacuum]
    exact congrArg (fun χ => ⟪T.vacuum, χ⟫_ℂ) u
  simp only [R.continued]
  rw [e]; exact b

/-- The restricted theory satisfies the axioms. -/
theorem wightman (hstar : ∀ v, j (o'.star v) = o.star (j v)) (hrot : ∀ g v, j (o'.rot g v) = o.rot g (j v)) (W : Wightman o T)
    (hΩ : (Ω:T.H) = T.vacuum) : Wightman o' T' where
  vacuum_unit := by rw [← i.norm_map,R.vacuum,hΩ,W.vacuum_unit]
  vacuum_mem := R.vacuum_mem
  cyclic := R.cyclic
  linear v z f g ψ := R.up_injective (by
    have h := W.linear (j v) z f g (R.up ψ)
    rw [← R.up_field,← R.up_field,← R.up_field] at h
    refine h.trans (Subtype.ext ?_)
    exact ((map_add i _ _).trans (congrArg (· + _) (map_smul i z _))).symm)
  linear_label z v w f ψ := R.up_injective (by
    have h := W.linear_label z (j v) (j w) f (R.up ψ)
    rw [← map_smul,← map_add,← R.up_field,← R.up_field,← R.up_field] at h
    refine h.trans (Subtype.ext ?_)
    exact ((map_add i _ _).trans (congrArg (· + _) (map_smul i z _))).symm)
  tempered v ψ χ := (W.tempered (j v) (R.up ψ) (R.up χ)).congr fun f => by
    rw [← R.up_field]; exact i.inner_map_map _ _
  adjoint v f g ψ χ h := by
    have e := W.adjoint (j v) f g (R.up ψ) (R.up χ) h
    rw [← hstar,← R.up_field,← R.up_field] at e
    rw [← i.inner_map_map,← i.inner_map_map (ψ:T'.H)]
    exact e
  poincare_one := by
    ext ψ
    apply i.injective
    rw [R.poincare,W.poincare_one]; rfl
  poincare_mul a b A B := by
    ext ψ
    apply i.injective
    rw [R.poincare,W.poincare_mul]
    change T.poincare a A (T.poincare b B (i ψ)) = i (T'.poincare a A (T'.poincare b B ψ))
    rw [R.poincare,R.poincare]
  poincare_continuous := R.poincare_continuous W
  poincare_domain a A ψ h := (R.domain _).mpr (by
    rw [R.poincare]; exact poincare_mem (o':=o') hrot W hΩ a A _ ((R.domain ψ).mp h))
  momentum_domain μ ψ h := R.momentum_domain W μ ψ h
  spectrum := R.spectrum W
  vacuum_invariant a A := i.injective (by rw [R.poincare,R.vacuum,hΩ,W.vacuum_invariant])
  covariant := R.covariant hrot W
  local_even v w f g s p ψ := R.up_injective (by
    simp only [R.up_field]
    refine W.local_even (j v) (j w) f g s ?_ (R.up ψ)
    exact (hrot _ v).symm.trans (congrArg j p))
  local_odd v w f g s p q ψ := R.up_injective (by
    have h := W.local_odd (j v) (j w) f g s ((hrot _ v).symm.trans ((congrArg j p).trans (map_neg j v)))
      ((hrot _ w).symm.trans ((congrArg j q).trans (map_neg j w))) (R.up ψ)
    simp only [← R.up_field] at h
    exact h.trans (Subtype.ext (map_neg i _).symm))
  analytic v := (W.analytic fun n => j (v n)).congr fun z _ => R.continued v z
  boundary v h := R.boundary W hΩ v h

/-- A unique vacuum stays unique. -/
theorem unique (hΩ : (Ω:T.H) = T.vacuum) (U : T.Unique) : T'.Unique := by
  intro ψ h
  obtain ⟨z,hz⟩ := U (i ψ) fun a => by rw [← R.poincare,h]
  exact ⟨z,i.injective (by rw [hz,map_smul,R.vacuum,hΩ])⟩

end Inclusion
end Restrict

/-! ## 5. The theorem -/

/-- Fewer labels give a theory on the closed subspace that their fields generate from the vacuum. -/
theorem restriction : Restriction := by
  intro V V' _ _ _ _ o o' j T hstar hrot W
  have hΩ : ((⟨T.vacuum,W.vacuum_mem⟩ : T.domain) : T.H) = T.vacuum := rfl
  obtain ⟨T',i,R⟩ := Restrict.exists_inclusion (o':=o') hrot W hΩ
  refine ⟨T',i,R.wightman hstar hrot W hΩ,R.unique hΩ,R.vacuum,R.poincare,R.continued,R.field,fun Ω h => ?_⟩
  obtain rfl : Ω = ⟨T.vacuum,W.vacuum_mem⟩ := Subtype.ext h
  exact R.map_domain

end
end TargetReconstruction
