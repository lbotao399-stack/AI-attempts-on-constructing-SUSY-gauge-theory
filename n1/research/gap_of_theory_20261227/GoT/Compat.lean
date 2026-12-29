import Mathlib

/-!
Names of newer Mathlib that Mathlib for Lean 4.19 does not have, with the same definitions.

The proofs in `GoT.Lib` and `GoT.Proof` were written for Lean 4.32. Definitions and lemmas are copied from
that Mathlib (Apache 2.0). Names used with dot notation must be root names; all others are in `GoT`.
Delete this file when the project moves to a Mathlib that has them.
-/

open MeasureTheory Filter Topology
open scoped ContDiff SchwartzMap InnerProductSpace NNReal ENNReal ComplexOrder

noncomputable section

/-! ## Temperate growth -/

section Growth

open Asymptotics

variable {ι 𝕜 D E F G H R : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

attribute [fun_prop] Function.HasTemperateGrowth
attribute [fun_prop] Function.HasTemperateGrowth.const ContinuousLinearMap.hasTemperateGrowth

namespace Function

theorem HasTemperateGrowth.isBigO_uniform {f : E → F} (h : f.HasTemperateGrowth) (N : ℕ) :
    ∃ k, ∀ n ≤ N, iteratedFDeriv ℝ n f =O[⊤] (fun x ↦ (1 + ‖x‖) ^ k) := by
  obtain ⟨k, C, _, hC⟩ := h.norm_iteratedFDeriv_le_uniform_aux N
  refine ⟨k, fun n hn => Asymptotics.isBigO_top.mpr ⟨C, fun x => ?_⟩⟩
  rw [norm_pow, Real.norm_of_nonneg (by positivity)]; exact hC n hn x

theorem HasTemperateGrowth.of_isBigO {f : E → F} (h : ContDiff ℝ ∞ f)
    (b : ∀ n, ∃ k, iteratedFDeriv ℝ n f =O[⊤] (fun x ↦ (1 + ‖x‖) ^ k)) : f.HasTemperateGrowth := by
  refine ⟨h, fun n => ?_⟩
  obtain ⟨k, hk⟩ := b n
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_top.mp hk
  refine ⟨k, C, fun x => (hC x).trans_eq ?_⟩
  rw [norm_pow, Real.norm_of_nonneg (by positivity)]

@[fun_prop]
theorem _root_.HasCompactSupport.hasTemperateGrowth {f : E → F} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) : f.HasTemperateGrowth := by
  refine ⟨h₂, fun n ↦ ?_⟩
  have hg : Continuous fun x ↦ ‖iteratedFDeriv ℝ n f x‖ :=
    (h₂.continuous_iteratedFDeriv <| mod_cast le_top).norm
  obtain ⟨x₀, hx₀⟩ := hg.exists_forall_ge_of_hasCompactSupport ((h₁.iteratedFDeriv (𝕜 := ℝ) n).norm)
  exact ⟨0, ‖iteratedFDeriv ℝ n f x₀‖, fun x ↦ by simpa using hx₀ x⟩

@[fun_prop]
theorem _root_.ContinuousLinearMap.bilinear_hasTemperateGrowth [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [NormedSpace 𝕜 E]
    (B : E →L[𝕜] F →L[𝕜] G) {f : D → E} {g : D → F} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : (fun x ↦ B (f x) (g x)).HasTemperateGrowth := by
  refine .of_isBigO ((B.bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp
    (hf.1.prodMk hg.1)) fun n => ?_
  rcases hf.isBigO_uniform n with ⟨k1, h1⟩
  rcases hg.isBigO_uniform n with ⟨k2, h2⟩
  use k1 + k2
  have estimate (x : D) : ‖iteratedFDeriv ℝ n (fun x ↦ B (f x) (g x)) x‖ ≤
      ‖B‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
    have := (B.bilinearRestrictScalars ℝ).norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x
      (n := n) (mod_cast le_top)
    rwa [ContinuousLinearMap.norm_bilinearRestrictScalars] at this
  refine (IsBigO.of_norm_le estimate).trans (.const_mul_left (.sum fun i hi ↦ ?_) _)
  simp_rw [mul_assoc, pow_add]
  rw [Finset.mem_range] at hi
  exact .const_mul_left (.mul (h1 i (by omega)).norm_left (h2 (n - i) (by omega)).norm_left) _

/-- Composition of two temperate growth functions is of temperate growth. -/
@[fun_prop]
theorem HasTemperateGrowth.comp {g : E → F} {f : D → E}
    (hg : g.HasTemperateGrowth) (hf : f.HasTemperateGrowth) : (g ∘ f).HasTemperateGrowth := by
  refine ⟨hg.1.comp hf.1, fun n ↦ ?_⟩
  obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform_aux n
  obtain ⟨k₂, C₂, hC₂, h₂⟩ := hg.norm_iteratedFDeriv_le_uniform_aux n
  have o (x : D) : 1 ≤ (1 + ‖x‖) ^ k₁ := one_le_pow₀ (by simp)
  have h₁' (x) : 1 + ‖f x‖ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by
    have := h₁ 0 (Nat.zero_le _) x
    rw [norm_iteratedFDeriv_zero] at this
    linarith [o x]
  refine ⟨k₁ * k₂ + k₁ * n, n.factorial * (C₂ * (1 + C₁) ^ k₂) * (1 + C₁) ^ n, fun x => ?_⟩
  have hg' : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C₂ * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ k₂ :=
    fun i hi => (h₂ i hi (f x)).trans (by gcongr; exact h₁' x)
  have hf' : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := by
    intro i hi hi'
    have q : 1 ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by nlinarith [o x]
    calc _ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i hi' x
      _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
      _ ≤ _ := le_self_pow₀ q (by omega)
  calc _ ≤ n.factorial * (C₂ * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ k₂) * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ n :=
      norm_iteratedFDeriv_comp_le hg.1 hf.1 (mod_cast le_top) x hg' hf'
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring

section Addition

variable {f g : E → F}

@[fun_prop]
theorem HasTemperateGrowth.neg (hf : f.HasTemperateGrowth) : (-f).HasTemperateGrowth := by
  refine ⟨hf.1.neg, fun n ↦ ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 n
  exact ⟨k, C, fun x ↦ by simpa [iteratedFDeriv_neg_apply] using h x⟩

@[fun_prop]
theorem HasTemperateGrowth.fun_neg (hf : f.HasTemperateGrowth) : (fun x => -f x).HasTemperateGrowth :=
  hf.neg

@[fun_prop]
theorem HasTemperateGrowth.add (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (f + g).HasTemperateGrowth := by
  refine ⟨hf.1.add hg.1, fun n => ?_⟩
  obtain ⟨k₁, C₁, _, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform_aux n
  obtain ⟨k₂, C₂, _, h₂⟩ := hg.norm_iteratedFDeriv_le_uniform_aux n
  refine ⟨k₁ + k₂, C₁ + C₂, fun x => ?_⟩
  have o : 1 ≤ 1 + ‖x‖ := by simp
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt.of_le (mod_cast le_top))
    (hg.1.contDiffAt.of_le (mod_cast le_top)), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h₁ n le_rfl x).trans ?_) ((h₂ n le_rfl x).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ o (by omega)) (by assumption)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ o (by omega)) (by assumption)

@[fun_prop]
theorem HasTemperateGrowth.fun_add (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun x => f x + g x).HasTemperateGrowth := hf.add hg

@[fun_prop]
theorem HasTemperateGrowth.sub (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (f - g).HasTemperateGrowth := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

@[fun_prop]
theorem HasTemperateGrowth.fun_sub (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun x => f x - g x).HasTemperateGrowth := hf.sub hg

@[fun_prop]
theorem HasTemperateGrowth.sum {f : ι → E → F} {s : Finset ι}
    (hf : ∀ i ∈ s, (f i).HasTemperateGrowth) : (∑ i ∈ s, f i ·).HasTemperateGrowth := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasTemperateGrowth.zero
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Addition

theorem HasTemperateGrowth.id : Function.HasTemperateGrowth (id : E → E) :=
  (ContinuousLinearMap.id ℝ E).hasTemperateGrowth

@[fun_prop]
theorem HasTemperateGrowth.id' : Function.HasTemperateGrowth (fun x : E ↦ x) := .id

@[fun_prop]
theorem HasTemperateGrowth.smul [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {f : E → 𝕜} {g : E → F} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : (f • g).HasTemperateGrowth :=
  (ContinuousLinearMap.lsmul ℝ 𝕜).bilinear_hasTemperateGrowth hf hg

@[fun_prop]
theorem HasTemperateGrowth.fun_smul [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]
    [IsScalarTower ℝ 𝕜 F] {f : E → 𝕜} {g : E → F} (hf : f.HasTemperateGrowth)
    (hg : g.HasTemperateGrowth) : (fun x => f x • g x).HasTemperateGrowth := hf.smul hg

section Ring

variable [NormedRing R] [NormedAlgebra ℝ R] {f g : E → R}

@[fun_prop]
theorem HasTemperateGrowth.mul (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (f * g).HasTemperateGrowth :=
  (ContinuousLinearMap.mul ℝ R).bilinear_hasTemperateGrowth hf hg

@[fun_prop]
theorem HasTemperateGrowth.fun_mul (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth) :
    (fun x => f x * g x).HasTemperateGrowth := hf.mul hg

@[fun_prop]
theorem HasTemperateGrowth.pow (hf : f.HasTemperateGrowth) (k : ℕ) : (f ^ k).HasTemperateGrowth := by
  induction k with
  | zero => simpa only [pow_zero] using HasTemperateGrowth.const (E := E) (1 : R)
  | succ k ih => rw [pow_succ]; exact ih.mul hf

@[fun_prop]
theorem HasTemperateGrowth.fun_pow (hf : f.HasTemperateGrowth) (k : ℕ) :
    (fun x => f x ^ k).HasTemperateGrowth := hf.pow k

end Ring

@[fun_prop]
theorem _root_.ContinuousLinearEquiv.hasTemperateGrowth (f : E ≃L[ℝ] F) :
    Function.HasTemperateGrowth f := f.toContinuousLinearMap.hasTemperateGrowth

@[fun_prop]
theorem Complex.hasTemperateGrowth_ofReal : Complex.ofReal.HasTemperateGrowth :=
  (Complex.ofRealCLM).hasTemperateGrowth

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

@[fun_prop]
theorem hasTemperateGrowth_inner_left (c : H) : (fun x => ⟪x, c⟫_ℝ).HasTemperateGrowth :=
  ((innerSL ℝ).flip c).hasTemperateGrowth

@[fun_prop]
theorem hasTemperateGrowth_inner_right (c : H) : (fun x => ⟪c, x⟫_ℝ).HasTemperateGrowth :=
  (innerSL ℝ c).hasTemperateGrowth

variable (H) in
@[fun_prop]
theorem hasTemperateGrowth_norm_sq : (fun x : H ↦ ‖x‖ ^ 2).HasTemperateGrowth := by
  have := (innerSL ℝ (E := H)).bilinear_hasTemperateGrowth (𝕜 := ℝ)
    (HasTemperateGrowth.id (E := H)) (HasTemperateGrowth.id (E := H))
  convert this using 2 with x
  exact (real_inner_self_eq_norm_sq x).symm

end Function

end Growth

/-! ## Operations on Schwartz functions -/

namespace SchwartzMap

variable {𝕜 D E F G H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

@[fun_prop]
theorem hasTemperateGrowth (f : 𝓢(E, F)) : Function.HasTemperateGrowth f := by
  refine ⟨f.smooth', fun n ↦ ?_⟩
  rcases f.decay 0 n with ⟨C, _, hC⟩
  exact ⟨0, C, by simpa using hC⟩

theorem hasFDerivAt (f : 𝓢(E, F)) (x : E) : HasFDerivAt f (fderiv ℝ f x) x :=
  f.differentiableAt.hasFDerivAt

/-- A smooth compactly supported function is a Schwartz function. -/
@[simps]
def _root_.HasCompactSupport.toSchwartzMap {f : E → F} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) : 𝓢(E, F) where
  toFun := f
  smooth' := h₂
  decay' k n := by
    have hg₁ : Continuous fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ :=
      (continuous_norm.pow k).mul (h₂.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).norm
    have hg₂ : HasCompactSupport fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖ :=
      (h₁.iteratedFDeriv (𝕜 := ℝ) n).norm.mul_left
    obtain ⟨x₀, hx₀⟩ := hg₁.exists_forall_ge_of_hasCompactSupport hg₂
    exact ⟨_, hx₀⟩

section Multiplication

variable [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedSpace 𝕜 F]

variable (F) in
open scoped Classical in
/-- The map `f ↦ (x ↦ g x • f x)` as a continuous `𝕜`-linear map on Schwartz space,
where `g` is a function of temperate growth. -/
def smulLeftCLM (g : E → 𝕜) : 𝓢(E, F) →L[𝕜] 𝓢(E, F) :=
  if hg : g.HasTemperateGrowth then
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul 𝕜 𝕜).flip hg
  else 0

theorem smulLeftCLM_apply {g : E → 𝕜} (hg : g.HasTemperateGrowth) (f : 𝓢(E, F)) :
    smulLeftCLM F g f = fun x ↦ g x • f x := by
  rw [smulLeftCLM, dif_pos hg]; rfl

@[simp]
theorem smulLeftCLM_apply_apply {g : E → 𝕜} (hg : g.HasTemperateGrowth) (f : 𝓢(E, F)) (x : E) :
    smulLeftCLM F g f x = g x • f x := by
  rw [smulLeftCLM_apply hg]

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 G]

@[simp]
theorem bilinLeftCLM_apply (B : E →L[𝕜] F →L[𝕜] G) {g : D → F} (hg : g.HasTemperateGrowth)
    (f : 𝓢(D, E)) : bilinLeftCLM B hg f = fun x => B (f x) (g x) := rfl

/-- Instance search of Lean 4.19 runs out of steps on this one. -/
instance homModule : Module 𝕜 (𝓢(D, F) →L[𝕜] 𝓢(D, G)) := ContinuousLinearMap.module

/-- The bilinear pairing of Schwartz functions. -/
def pairing (B : E →L[𝕜] F →L[𝕜] G) : 𝓢(D, E) →ₗ[𝕜] 𝓢(D, F) →L[𝕜] 𝓢(D, G) where
  toFun f := bilinLeftCLM B.flip f.hasTemperateGrowth
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem pairing_apply (B : E →L[𝕜] F →L[𝕜] G) (f : 𝓢(D, E)) (g : 𝓢(D, F)) :
    pairing B f g = fun x ↦ B (f x) (g x) := rfl

@[simp]
theorem pairing_apply_apply (B : E →L[𝕜] F →L[𝕜] G) (f : 𝓢(D, E)) (g : 𝓢(D, F)) (x : D) :
    pairing B f g x = B (f x) (g x) := rfl

end Multiplication

section Postcomp

variable [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] [NormedSpace 𝕜 G] [SMulCommClass ℝ 𝕜 G]

/-- Postcomposition with a continuous linear map is a continuous linear map on Schwartz functions. -/
def postcompCLM (L : F →L[𝕜] G) : 𝓢(E, F) →L[𝕜] 𝓢(E, G) :=
  mkCLM (fun f ↦ L ∘ f) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun f ↦ (L.restrictScalars ℝ).contDiff.comp f.smooth') <| by
  intro ⟨k, n⟩
  refine ⟨{⟨k, n⟩}, ‖L‖, by positivity, fun f x => ?_⟩
  simp only [Finset.sup_singleton, schwartzSeminormFamily_apply]
  calc
    _ = ‖x‖ ^ k * ‖(L.restrictScalars ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f x)‖ := by
      congr
      exact (L.restrictScalars ℝ).iteratedFDeriv_comp_left f.smooth'.contDiffAt (mod_cast le_top)
    _ ≤ ‖x‖ ^ k * (‖L‖ * ‖iteratedFDeriv ℝ n f x‖) := by
      gcongr
      apply (L.restrictScalars ℝ).norm_compContinuousMultilinearMap_le
    _ = ‖L‖ * (‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by ring
    _ ≤ ‖L‖ * (SchwartzMap.seminorm 𝕜 k n) f := by
      gcongr; exact le_seminorm 𝕜 k n f x

@[simp]
theorem postcompCLM_apply (L : F →L[𝕜] G) (f : 𝓢(E, F)) (x : E) : f.postcompCLM L x = L (f x) :=
  rfl

variable (𝕜) in
/-- Translating the argument as a continuous linear map on Schwartz space. -/
def compSubConstCLM (a : E) : 𝓢(E, F) →L[𝕜] 𝓢(E, F) :=
  compCLMOfAntilipschitz (g := fun x ↦ x - a) (K := 1) 𝕜 (by fun_prop)
    (fun _ _ ↦ by simp [edist_dist, dist_eq_norm])

@[simp]
theorem compSubConstCLM_apply (f : 𝓢(E, F)) (a x : E) :
    f.compSubConstCLM 𝕜 a x = f (x - a) := rfl

variable (𝕜 E F) in
theorem toBoundedContinuousFunctionCLM_injective :
    Function.Injective (toBoundedContinuousFunctionCLM 𝕜 E F) :=
  fun _ _ h ↦ DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun h x

end Postcomp

end SchwartzMap

/-! ## Smaller root names -/

namespace MeasureTheory.Integrable

variable {α β δ 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace δ] {μ : Measure α}

theorem smul_bdd [NormedField 𝕜] [NormedAddCommGroup β] [NormedSpace 𝕜 β] {f : α → β} {φ : α → 𝕜}
    (hφ : Integrable φ μ) (C : ℝ) (hf1 : AEStronglyMeasurable f μ) (hf2 : ∀ᵐ a ∂μ, ‖f a‖ ≤ C) :
    Integrable (φ • f) μ :=
  hφ.smul_of_top_left (memLp_top_of_bound hf1 C hf2)

theorem mul_bdd [NormedField 𝕜] {f g : α → 𝕜} {c : ℝ} (hf : Integrable f μ)
    (hg : AEStronglyMeasurable g μ) (hg_bound : ∀ᵐ x ∂μ, ‖g x‖ ≤ c) :
    Integrable (fun x => f x * g x) μ :=
  hf.smul_bdd c hg hg_bound

end MeasureTheory.Integrable

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E)
  [K.HasOrthogonalProjection]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- The orthogonal projection onto a subspace as a map from the full space to itself. -/
def starProjection : E →L[𝕜] E := K.subtypeL ∘L K.orthogonalProjection

theorem starProjection_apply (x : E) : K.starProjection x = K.orthogonalProjection x := rfl

@[simp]
theorem starProjection_apply_mem (x : E) : K.starProjection x ∈ K := (K.orthogonalProjection x).2

variable {K}

@[simp]
theorem starProjection_inner_eq_zero (v w : E) (hw : w ∈ K) : ⟪v - K.starProjection v, w⟫ = 0 :=
  K.orthogonalProjection_inner_eq_zero v w hw

theorem eq_starProjection_of_mem_of_inner_eq_zero {u v : E} (hvm : v ∈ K)
    (hvo : ∀ w ∈ K, ⟪u - v, w⟫ = 0) : K.starProjection u = v :=
  K.eq_orthogonalProjection_of_mem_of_inner_eq_zero hvm hvo

theorem starProjection_eq_self_iff {v : E} : K.starProjection v = v ↔ v ∈ K :=
  K.orthogonalProjection_eq_self_iff

variable (K)

theorem starProjection_norm_le : ‖K.starProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
    K.orthogonalProjection.le_of_opNorm_le K.orthogonalProjection_norm_le v

theorem norm_starProjection_apply_le (v : E) : ‖K.starProjection v‖ ≤ ‖v‖ := by
  simpa using K.starProjection.le_of_opNorm_le K.starProjection_norm_le v

theorem inner_starProjection_left_eq_right (u v : E) :
    ⟪K.starProjection u, v⟫ = ⟪u, K.starProjection v⟫ :=
  K.inner_orthogonalProjection_left_eq_right u v

end Submodule

namespace ContinuousLinearEquiv

variable {G R₁ M₁ : Type*} [Semiring R₁] [AddCommMonoid M₁] [TopologicalSpace M₁] [Module R₁ M₁]
  [Group G] [DistribMulAction G M₁] [ContinuousConstSMul G M₁] [SMulCommClass G R₁ M₁]

/-- Scalar multiplication by a group element as a continuous linear equivalence. -/
def smulLeft : G →* M₁ ≃L[R₁] M₁ where
  toFun g := ⟨DistribMulAction.toModuleAut _ _ g, continuous_const_smul _, continuous_const_smul _⟩
  map_mul' _ _ := toLinearEquiv_injective <| map_mul (DistribMulAction.toModuleAut _ _) _ _
  map_one' := toLinearEquiv_injective <| map_one <| DistribMulAction.toModuleAut _ _

@[simp] theorem smulLeft_apply_apply (g : G) (x : M₁) : (smulLeft g : M₁ ≃L[R₁] M₁) x = g • x := rfl

end ContinuousLinearEquiv

/-! ## Notation classes for the Fourier transform and line derivatives -/

namespace GoT

universe u v w

/-- The notation class of newer Mathlib for the Fourier transform. -/
class FourierTransform (E : Type u) (F : outParam (Type v)) where
  /-- `𝓕 f` is the Fourier transform of `f`. -/
  fourier : E → F

/-- The notation class of newer Mathlib for the inverse Fourier transform. -/
class FourierTransformInv (E : Type u) (F : outParam (Type v)) where
  /-- `𝓕⁻ f` is the inverse Fourier transform of `f`. -/
  fourierInv : E → F

namespace FourierTransform

export FourierTransformInv (fourierInv)

@[inherit_doc] scoped notation "𝓕" => fourier
@[inherit_doc] scoped notation "𝓕⁻" => fourierInv

end FourierTransform

/-- The notation class of newer Mathlib for line derivatives. -/
class LineDeriv (V : Type u) (E : Type v) (F : outParam (Type w)) where
  /-- `∂_{v} f` is the line derivative of `f` in direction `v`. -/
  lineDerivOp : V → E → F

namespace LineDeriv

@[inherit_doc] scoped notation "∂_{" v "}" => LineDeriv.lineDerivOp v

/-- `∂^{m} f` is the iterated line derivative of `f`, where `m` is a finite number of directions. -/
def iteratedLineDerivOp {V E : Type*} [LineDeriv V E E] {n : ℕ} : (Fin n → V) → E → E :=
  Nat.recOn n (fun _ ↦ id) (fun _ rec y ↦ LineDeriv.lineDerivOp (y 0) ∘ rec (Fin.tail y))

@[inherit_doc] scoped notation "∂^{" v "}" => LineDeriv.iteratedLineDerivOp v

theorem iteratedLineDerivOp_succ_left {V E : Type*} [LineDeriv V E E] {n : ℕ} (m : Fin (n + 1) → V)
    (f : E) : ∂^{m} f = ∂_{m 0} (∂^{Fin.tail m} f) := rfl

end LineDeriv

open scoped GoT.FourierTransform GoT.LineDeriv

section Functions

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

instance [FiniteDimensional ℝ V] : FourierTransform (V → E) (V → E) := ⟨Real.fourierIntegral⟩
instance [FiniteDimensional ℝ V] : FourierTransformInv (V → E) (V → E) := ⟨Real.fourierIntegralInv⟩

variable [FiniteDimensional ℝ V]

theorem Real.fourier_eq' (f : V → E) (w : V) :
    𝓕 f w = ∫ v, Complex.exp (↑(-2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • f v :=
  _root_.Real.fourierIntegral_eq' f w

theorem Real.fourierInv_eq' (f : V → E) (w : V) :
    𝓕⁻ f w = ∫ v, Complex.exp (↑(2 * Real.pi * ⟪v, w⟫_ℝ) * Complex.I) • f v :=
  _root_.Real.fourierIntegralInv_eq' f w

theorem Real.fourierInv_eq_fourier_neg (f : V → E) (w : V) : 𝓕⁻ f w = 𝓕 f (-w) :=
  _root_.Real.fourierIntegralInv_eq_fourierIntegral_neg f w

end Functions

section Schwartz

variable {𝕜 V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

instance : FourierTransform 𝓢(V, E) 𝓢(V, E) := ⟨fun f => _root_.SchwartzMap.fourierTransformCLM ℂ f⟩

instance : FourierTransformInv 𝓢(V, E) 𝓢(V, E) :=
  ⟨(_root_.SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := V)))
      ∘L (_root_.SchwartzMap.fourierTransformCLM ℂ)⟩

theorem SchwartzMap.fourier_coe (f : 𝓢(V, E)) : 𝓕 f = 𝓕 (f : V → E) := rfl

theorem SchwartzMap.fourierInv_coe (f : 𝓢(V, E)) : 𝓕⁻ f = 𝓕⁻ (f : V → E) := by
  ext x
  exact (Real.fourierInv_eq_fourier_neg f x).symm

namespace FourierTransform

@[simp] theorem fourier_add (f g : 𝓢(V, E)) : 𝓕 (f + g) = 𝓕 f + 𝓕 g :=
  map_add (_root_.SchwartzMap.fourierTransformCLM ℂ) f g

@[simp] theorem fourier_neg (f : 𝓢(V, E)) : 𝓕 (-f) = -𝓕 f :=
  map_neg (_root_.SchwartzMap.fourierTransformCLM ℂ) f

@[simp] theorem fourierInv_add (f g : 𝓢(V, E)) : 𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g :=
  ContinuousLinearMap.map_add _ f g

variable [CompleteSpace E]

@[simp] theorem fourierInv_fourier_eq (f : 𝓢(V, E)) : 𝓕⁻ (𝓕 f) = f :=
  (_root_.SchwartzMap.fourierTransformCLE ℂ).symm_apply_apply f

@[simp] theorem fourier_fourierInv_eq (f : 𝓢(V, E)) : 𝓕 (𝓕⁻ f) = f :=
  (_root_.SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply f

end FourierTransform

namespace FourierTransform

variable [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E]

@[simp] theorem fourier_smul (c : 𝕜) (f : 𝓢(V, E)) : 𝓕 (c • f) = c • 𝓕 f :=
  (_root_.SchwartzMap.fourierTransformCLM 𝕜).map_smul c f

@[simp] theorem fourierInv_smul (c : 𝕜) (f : 𝓢(V, E)) : 𝓕⁻ (c • f) = c • 𝓕⁻ f :=
  ((_root_.SchwartzMap.compCLMOfContinuousLinearEquiv 𝕜 (D := V) (E := V) (F := E)
    (LinearIsometryEquiv.neg ℝ (E := V))) ∘L (_root_.SchwartzMap.fourierTransformCLM 𝕜)).map_smul c f

end FourierTransform

end Schwartz

namespace FourierTransform

variable (R E : Type*) {F : Type*} [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]

/-- What `fourierCLM` and `fourierCLE` need. Newer Mathlib splits this into several classes. -/
class Laws (R E : Type*) [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [FourierTransform E E] [FourierTransformInv E E] : Prop where
  add (f g : E) : 𝓕 (f + g) = 𝓕 f + 𝓕 g
  smul (c : R) (f : E) : 𝓕 (c • f) = c • 𝓕 f
  cont : Continuous (𝓕 : E → E)
  inv_add (f g : E) : 𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g
  inv_smul (c : R) (f : E) : 𝓕⁻ (c • f) = c • 𝓕⁻ f
  inv_cont : Continuous (𝓕⁻ : E → E)
  left (f : E) : 𝓕⁻ (𝓕 f) = f
  right (f : E) : 𝓕 (𝓕⁻ f) = f

variable [FourierTransform E E] [FourierTransformInv E E] [Laws R E]

/-- The Fourier transform as a continuous linear map. -/
def fourierCLM : E →L[R] E where
  toFun := 𝓕
  map_add' := Laws.add R
  map_smul' := Laws.smul
  cont := Laws.cont R

/-- The inverse Fourier transform as a continuous linear map. -/
def fourierInvCLM : E →L[R] E where
  toFun := 𝓕⁻
  map_add' := Laws.inv_add R
  map_smul' := Laws.inv_smul
  cont := Laws.inv_cont R

/-- The Fourier transform as a continuous linear equivalence. -/
def fourierCLE : E ≃L[R] E where
  toFun := 𝓕
  map_add' := Laws.add R
  map_smul' := Laws.smul
  invFun := 𝓕⁻
  left_inv := Laws.left R
  right_inv := Laws.right R
  continuous_toFun := Laws.cont R
  continuous_invFun := Laws.inv_cont R

variable {E}

@[simp] theorem fourierCLM_apply (f : E) : fourierCLM R E f = 𝓕 f := rfl
@[simp] theorem fourierInvCLM_apply (f : E) : fourierInvCLM R E f = 𝓕⁻ f := rfl
@[simp] theorem fourierCLE_apply (f : E) : fourierCLE R E f = 𝓕 f := rfl
@[simp] theorem fourierCLE_symm_apply (f : E) : (fourierCLE R E).symm f = 𝓕⁻ f := rfl

end FourierTransform

section Schwartz

variable {𝕜 V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E] [CompleteSpace E]

instance : FourierTransform.Laws 𝕜 𝓢(V, E) where
  add := FourierTransform.fourier_add
  smul := FourierTransform.fourier_smul
  cont := (_root_.SchwartzMap.fourierTransformCLM ℂ).continuous
  inv_add := FourierTransform.fourierInv_add
  inv_smul := FourierTransform.fourierInv_smul
  inv_cont := ContinuousLinearMap.continuous _
  left := FourierTransform.fourierInv_fourier_eq
  right := FourierTransform.fourier_fourierInv_eq

end Schwartz

/-! ## Line derivatives of Schwartz functions -/

section Line

variable {𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

instance : LineDeriv E 𝓢(E, F) 𝓢(E, F) := ⟨fun m f => _root_.SchwartzMap.pderivCLM ℝ m f⟩

theorem SchwartzMap.lineDerivOp_apply_eq_fderiv (m : E) (f : 𝓢(E, F)) (x : E) :
    ∂_{m} f x = fderiv ℝ f x m := rfl

theorem SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv {n : ℕ} {m : Fin n → E} {f : 𝓢(E, F)}
    {x : E} : ∂^{m} f x = iteratedFDeriv ℝ n f x m := by
  have : ∂^{m} f = _root_.SchwartzMap.iteratedPDeriv ℝ m f := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [LineDeriv.iteratedLineDerivOp_succ_left, ih, _root_.SchwartzMap.iteratedPDeriv_succ_left]; rfl
  rw [this, _root_.SchwartzMap.iteratedPDeriv_eq_iteratedFDeriv]

namespace LineDeriv

@[simp] theorem lineDerivOp_add (m : E) (f g : 𝓢(E, F)) : ∂_{m} (f + g) = ∂_{m} f + ∂_{m} g :=
  map_add (_root_.SchwartzMap.pderivCLM ℝ m) f g

@[simp] theorem lineDerivOp_neg (m : E) (f : 𝓢(E, F)) : ∂_{m} (-f) = -∂_{m} f :=
  map_neg (_root_.SchwartzMap.pderivCLM ℝ m) f

theorem iteratedLineDerivOp_add {n : ℕ} (m : Fin n → E) (f g : 𝓢(E, F)) :
    ∂^{m} (f + g) = ∂^{m} f + ∂^{m} g := by
  induction n with
  | zero => rfl
  | succ n ih => simp_rw [iteratedLineDerivOp_succ_left, ih, lineDerivOp_add]

@[simp] theorem iteratedLineDerivOp_neg {n : ℕ} (m : Fin n → E) (f : 𝓢(E, F)) :
    ∂^{m} (-f) = -∂^{m} f := by
  induction n with
  | zero => rfl
  | succ n ih => simp_rw [iteratedLineDerivOp_succ_left, ih, lineDerivOp_neg]

variable [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

@[simp] theorem lineDerivOp_smul (m : E) (c : 𝕜) (f : 𝓢(E, F)) : ∂_{m} (c • f) = c • ∂_{m} f :=
  map_smul (_root_.SchwartzMap.pderivCLM 𝕜 m) c f

theorem iteratedLineDerivOp_smul {n : ℕ} (m : Fin n → E) (c : 𝕜) (f : 𝓢(E, F)) :
    ∂^{m} (c • f) = c • ∂^{m} f := by
  induction n with
  | zero => rfl
  | succ n ih => simp_rw [iteratedLineDerivOp_succ_left, ih, lineDerivOp_smul]

variable (𝕜 F) in
/-- The iterated line derivative as a continuous linear map. -/
def iteratedLineDerivOpCLM {n : ℕ} (m : Fin n → E) : 𝓢(E, F) →L[𝕜] 𝓢(E, F) where
  toFun := fun f => ∂^{m} f
  map_add' := iteratedLineDerivOp_add m
  map_smul' := iteratedLineDerivOp_smul m
  cont := by
    induction n with
    | zero => exact continuous_id
    | succ n ih =>
      exact (_root_.SchwartzMap.pderivCLM 𝕜 (m 0)).continuous.comp (ih fun i => m i.succ)

@[simp] theorem iteratedLineDerivOpCLM_apply {n : ℕ} (m : Fin n → E) (f : 𝓢(E, F)) :
    iteratedLineDerivOpCLM 𝕜 F m f = ∂^{m} f := rfl

end LineDeriv

end Line

/-! ## Fourier transform and derivatives -/

section FourierDeriv

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem SchwartzMap.fourier_lineDerivOp_eq (f : 𝓢(V, E)) (m : V) :
    𝓕 (∂_{m} f) = (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM E (fun x => ⟪x, m⟫_ℝ) (𝓕 f) := by
  ext x
  have t : (fun x => ⟪x, m⟫_ℝ).HasTemperateGrowth := by fun_prop
  have d : Integrable (fderiv ℝ f) := (_root_.SchwartzMap.fderivCLM ℝ f).integrable
  rw [_root_.SchwartzMap.smul_apply, _root_.SchwartzMap.smulLeftCLM_apply_apply t]
  have a := congrFun (_root_.Real.fourierIntegral_fderiv f.integrable f.differentiable d) x
  have b : _root_.Real.fourierIntegral (fun y => fderiv ℝ f y m) x =
      _root_.Real.fourierIntegral (fderiv ℝ f) x m := by
    rw [_root_.Real.fourierIntegral_eq, _root_.Real.fourierIntegral_eq,
      ContinuousLinearMap.integral_apply]
    · rfl
    · exact (_root_.Real.fourierIntegral_convergent_iff _).2 d
  change _root_.Real.fourierIntegral (fun y => fderiv ℝ f y m) x = _
  rw [b, a]
  simp [VectorFourier.fourierSMulRight_apply]
  rfl

theorem SchwartzMap.lineDerivOp_fourierInv_eq (f : 𝓢(V, E)) (m : V) :
    ∂_{m} (𝓕⁻ f) = 𝓕⁻ ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM E (fun x => ⟪x, m⟫_ℝ) f) := by
  rw [← FourierTransform.fourierInv_fourier_eq (∂_{m} (𝓕⁻ f)), SchwartzMap.fourier_lineDerivOp_eq,
    FourierTransform.fourier_fourierInv_eq]

end FourierDeriv

/-! ## Convolution -/

section Convolution

open Convolution

variable {𝕜 E F₁ F₂ F₃ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃]

/-- The bilinear convolution of Schwartz functions. -/
def SchwartzMap.convolution [RCLike 𝕜] [NormedSpace 𝕜 F₁] [SMulCommClass ℂ 𝕜 F₁] [NormedSpace 𝕜 F₂]
    [SMulCommClass ℂ 𝕜 F₂] [NormedSpace 𝕜 F₃] [SMulCommClass ℂ 𝕜 F₃] [CompleteSpace F₂] [CompleteSpace F₃]
    (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) : 𝓢(E, F₁) →ₗ[𝕜] 𝓢(E, F₂) →L[𝕜] 𝓢(E, F₃) where
  toFun f := FourierTransform.fourierInvCLM 𝕜 𝓢(E, F₃) ∘L _root_.SchwartzMap.pairing B (𝓕 f) ∘L
    FourierTransform.fourierCLM 𝕜 𝓢(E, F₂)
  map_add' := by simp
  map_smul' := by simp

theorem SchwartzMap.fourier_convolution [RCLike 𝕜] [NormedSpace 𝕜 F₁] [SMulCommClass ℂ 𝕜 F₁]
    [NormedSpace 𝕜 F₂] [SMulCommClass ℂ 𝕜 F₂] [NormedSpace 𝕜 F₃] [SMulCommClass ℂ 𝕜 F₃]
    [CompleteSpace F₂] [CompleteSpace F₃] (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) :
    𝓕 (SchwartzMap.convolution B f g) = SchwartzMap.pairing B (𝓕 f) (𝓕 g) :=
  FourierTransform.fourier_fourierInv_eq _

variable [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃]

theorem Real.fourier_bilin_convolution_eq (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) :
    𝓕 (f₁ ⋆[B] f₂) ξ = B (𝓕 f₁ ξ) (𝓕 f₂ ξ) := by
  have e (f : E → F₁) : 𝓕 f ξ = ∫ v, _root_.Real.fourierChar (-⟪v, ξ⟫_ℝ) • f v := rfl
  have e' (f : E → F₂) : 𝓕 f ξ = ∫ v, _root_.Real.fourierChar (-⟪v, ξ⟫_ℝ) • f v := rfl
  calc
  _ = ∫ x, _root_.Real.fourierChar (-⟪x, ξ⟫_ℝ) • ∫ y, B.flip (f₂ y) (f₁ (x - y)) := by
    rw [← convolution_flip]; rfl
  _ = ∫ x, ∫ y, _root_.Real.fourierChar (-⟪x, ξ⟫_ℝ) • B.flip (f₂ y) (f₁ (x - y)) := by
    congr 1; ext x
    simp_rw [Circle.smul_def, integral_smul]
  _ = ∫ y, ∫ x, _root_.Real.fourierChar (-⟪x, ξ⟫_ℝ) • B.flip (f₂ y) (f₁ (x - y)) := by
    refine integral_integral_swap ?_
    have hB := hf₂.convolution_integrand B.flip hf₁
    refine hB.mono ?_ ?_
    · exact (_root_.Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul
        hB.aestronglyMeasurable
    · exact .of_forall fun ⟨x, y⟩ => by simp [Function.uncurry]
  _ = ∫ y, ∫ x, _root_.Real.fourierChar (-⟪y + x, ξ⟫_ℝ) • B (f₁ x) (f₂ y) := by
    congr 1; ext y
    rw [← integral_add_right_eq_self _ y]
    simp [add_comm y]
  _ = ∫ y, ∫ x, _root_.Real.fourierChar (-⟪y, ξ⟫_ℝ) • _root_.Real.fourierChar (-⟪x, ξ⟫_ℝ) •
      B (f₁ x) (f₂ y) := by
    simp_rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, smul_smul]
  _ = ∫ y, B (∫ x, _root_.Real.fourierChar (-⟪x, ξ⟫_ℝ) • f₁ x)
      (_root_.Real.fourierChar (-⟪y, ξ⟫_ℝ) • f₂ y) := by
    congr 1; ext y
    have i := (_root_.Real.fourierIntegral_convergent_iff ξ).2 hf₁
    have := ((B.flip (_root_.Real.fourierChar (-⟪y, ξ⟫_ℝ) • f₂ y)).integral_comp_comm i)
    simp only [ContinuousLinearMap.flip_apply] at this
    rw [← this]
    simp [Circle.smul_def]
  _ = _ := by
    rw [ContinuousLinearMap.integral_comp_comm _ ((_root_.Real.fourierIntegral_convergent_iff ξ).2 hf₂),
      ← e, ← e']

theorem SchwartzMap.fourier_convolution_apply (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂))
    (x : E) : 𝓕 (SchwartzMap.convolution B f g) x = 𝓕 (f ⋆[B] g) x := by
  rw [SchwartzMap.fourier_convolution, Real.fourier_bilin_convolution_eq B f.integrable g.integrable]
  exact SchwartzMap.pairing_apply_apply _ _ _ _

/-- The convolution on Schwartz functions is equal to the convolution on functions. -/
theorem SchwartzMap.convolution_apply (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) (x : E) :
    SchwartzMap.convolution B f g x = (f ⋆[B] g) x := by
  have e : 𝓕 (f ⋆[B] g) = (𝓕 (SchwartzMap.convolution B f g) : 𝓢(E, F₃)) :=
    funext fun y => (SchwartzMap.fourier_convolution_apply B f g y).symm
  have i : Integrable (𝓕 (f ⋆[B] g)) := by rw [e]; exact _root_.SchwartzMap.integrable _
  have c : Continuous (f ⋆[B] g) := by
    refine BddAbove.continuous_convolution_right_of_integrable B ?_ f.integrable g.continuous
    exact ⟨_root_.SchwartzMap.seminorm ℝ 0 0 g, fun x ⟨y, hy⟩ ↦
      hy ▸ _root_.SchwartzMap.norm_le_seminorm ℝ g y⟩
  rw [← congrFun (c.fourier_inversion (f.integrable.integrable_convolution B g.integrable) i) x]
  conv_lhs => rw [← FourierTransform.fourierInv_fourier_eq (SchwartzMap.convolution B f g)]
  rw [SchwartzMap.fourierInv_coe, ← e]; rfl

end Convolution

/-! ## Single lemmas -/

section Apply

/-! Newer Mathlib states `(f + g) x = f x + g x` once, for all function-like types with pointwise
operations. `Pointwise F α β` says that `F` is such a type. -/

/-- Addition, negation and subtraction of `F` are pointwise. -/
class PointwiseGroup (F : Type*) (α β : outParam Type*) [FunLike F α β] [AddCommGroup F]
    [AddCommGroup β] : Prop where
  add (f g : F) (x : α) : (f + g) x = f x + g x
  zero (x : α) : (0 : F) x = 0

/-- Scalar multiplication of `F` is pointwise. -/
class PointwiseSMul (𝕜 F : Type*) (α β : outParam Type*) [FunLike F α β] [SMul 𝕜 F]
    [SMul 𝕜 β] : Prop where
  smul (c : 𝕜) (f : F) (x : α) : (c • f) x = c • f x

section

variable {F α β : Type*} [FunLike F α β] [AddCommGroup F] [AddCommGroup β] [PointwiseGroup F α β]

/-- Evaluation at `x`. -/
def evalHom (x : α) : F →+ β where
  toFun f := f x
  map_zero' := PointwiseGroup.zero x
  map_add' f g := PointwiseGroup.add f g x

theorem add_apply (f g : F) (x : α) : (f + g) x = f x + g x := PointwiseGroup.add f g x
theorem zero_apply (x : α) : (0 : F) x = 0 := PointwiseGroup.zero x
theorem neg_apply (f : F) (x : α) : (-f) x = -f x := map_neg (evalHom (F := F) x) f
theorem sub_apply (f g : F) (x : α) : (f - g) x = f x - g x := map_sub (evalHom (F := F) x) f g
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → F) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (evalHom (F := F) x) f s

end

theorem smul_apply {𝕜 F α β : Type*} [FunLike F α β] [SMul 𝕜 F] [SMul 𝕜 β] [PointwiseSMul 𝕜 F α β]
    (c : 𝕜) (f : F) (x : α) : (c • f) x = c • f x := PointwiseSMul.smul c f x

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

instance : PointwiseGroup 𝓢(E, F) E F := ⟨fun _ _ _ => rfl, fun _ => rfl⟩

instance {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    PointwiseSMul 𝕜 𝓢(E, F) E F := ⟨fun _ _ _ => rfl⟩

end

section

variable {R S M N : Type*} [Ring R] [Ring S] {σ : R →+* S} [TopologicalSpace M] [AddCommGroup M]
  [Module R M] [TopologicalSpace N] [AddCommGroup N] [Module S N] [IsTopologicalAddGroup N]

instance : PointwiseGroup (M →SL[σ] N) M N := ⟨fun _ _ _ => rfl, fun _ => rfl⟩

instance {T : Type*} [Monoid T] [DistribMulAction T N] [SMulCommClass S T N]
    [ContinuousConstSMul T N] : PointwiseSMul T (M →SL[σ] N) M N := ⟨fun _ _ _ => rfl⟩

end

section

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

theorem mul_apply_eq_comp (f g : M →L[R] M) (x : M) : (f * g) x = f (g x) := rfl
theorem one_apply_eq_self (x : M) : (1 : M →L[R] M) x = x := rfl

end

end Apply

theorem EuclideanSpace.norm_sq_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (x : EuclideanSpace 𝕜 n) :
    ‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ x

theorem EuclideanSpace.real_norm_sq_eq {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    ‖x‖ ^ 2 = ∑ i, (x i) ^ 2 := by simp [EuclideanSpace.norm_sq_eq]

theorem Real.norm_exp_I_mul_ofReal_sub_one_le {x : ℝ} :
    ‖Complex.exp (Complex.I * x) - (1 : ℂ)‖ ≤ ‖x‖ := by
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivWithinAt (fun t : ℝ => Complex.exp (Complex.I * t))
      (Complex.exp (Complex.I * t) * Complex.I) (Set.uIcc 0 x) t := fun t _ => by
    have a : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    exact a.cexp.hasDerivWithinAt
  have := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) h
    (fun t _ => by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa using this

theorem tsupport_comp_eq_preimage {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero α]
    (g : Y → α) (f : X ≃ₜ Y) : tsupport (g ∘ f) = f ⁻¹' tsupport g := by
  rw [tsupport, tsupport, Function.support_comp_eq_preimage, f.preimage_closure]

section Calculus

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem iteratedFDeriv_sub_apply {i : ℕ} {f g : E → F} {x : E} (hf : ContDiffAt 𝕜 i f x)
    (hg : ContDiffAt 𝕜 i g x) :
    iteratedFDeriv 𝕜 i (f - g) x = iteratedFDeriv 𝕜 i f x - iteratedFDeriv 𝕜 i g x := by
  rw [sub_eq_add_neg, iteratedFDeriv_add_apply hf (g := -g) hg.neg, iteratedFDeriv_neg_apply, ← sub_eq_add_neg]

theorem norm_iteratedFDeriv_one {x : E} (f : E → F) : ‖iteratedFDeriv 𝕜 1 f x‖ = ‖fderiv 𝕜 f x‖ := by
  rw [← norm_fderiv_iteratedFDeriv]
  have : iteratedFDeriv 𝕜 0 f = (continuousMultilinearCurryFin0 𝕜 E F).symm ∘ f := by
    ext; simp
  rw [this, LinearIsometryEquiv.comp_fderiv]
  exact LinearIsometry.norm_toContinuousLinearMap_comp
    (continuousMultilinearCurryFin0 𝕜 E F).symm.toLinearIsometry

theorem iteratedFDeriv_comp_const_smul {i : ℕ} {f : E → F} (a : 𝕜) (hf : ContDiff 𝕜 i f) :
    iteratedFDeriv 𝕜 i (fun z ↦ f (a • z)) = fun x ↦ a ^ i • iteratedFDeriv 𝕜 i f (a • x) := by
  funext x
  have := (a • ContinuousLinearMap.id 𝕜 E).iteratedFDeriv_comp_right hf x le_rfl
  change iteratedFDeriv 𝕜 i (f ∘ (a • ContinuousLinearMap.id 𝕜 E)) x = _
  rw [this]
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousMultilinearMap.smul_apply]
  rw [ContinuousMultilinearMap.map_smul_univ]; simp

end Calculus

section Approx

open Function

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {ε : E → ℝ}

theorem _root_.Continuous.exists_contDiff_approx (n : ℕ∞)
    (f_cont : Continuous f) (ε_cont : Continuous ε) (ε_pos : ∀ x, 0 < ε x) :
    ∃ g : E → F, ContDiff ℝ n g ∧ (∀ x, dist (g x) (f x) < ε x) ∧ support g ⊆ support f := by
  let t (x : E) : Set F := Metric.ball (f x) (ε x) ∩ {y | f x = 0 → y = 0}
  have c (x) : Convex ℝ (t x) := by
    refine (convex_ball _ _).inter ?_
    intro y hy z hz a b _ _ _ hx
    simp [hy hx, hz hx]
  obtain ⟨g, hg⟩ := exists_smooth_forall_mem_convex_of_local_const (modelWithCornersSelf ℝ E) c fun x => by
    refine ⟨f x, ?_⟩
    have a : ∀ᶠ y in 𝓝 x, dist (f x) (f y) < ε y :=
      (continuous_const.dist f_cont).continuousAt.eventually_lt ε_cont.continuousAt (by simpa using ε_pos x)
    by_cases h : f x = 0
    · filter_upwards [a] with y hy using ⟨hy, fun _ => h⟩
    · filter_upwards [a, f_cont.continuousAt.eventually_ne h] with y hy hy' using ⟨hy, fun h => absurd h hy'⟩
  exact ⟨g, (g.contMDiff.contDiff).of_le (mod_cast le_top), fun x => (hg x).1,
    fun x hx hx' => hx ((hg x).2 hx')⟩

end Approx

section Poly

open MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem funext_fin {n : ℕ} {p : MvPolynomial (Fin n) R}
    (s : Fin n → Set R) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x ∈ Set.pi .univ s, eval x p = 0) : p = 0 := by
  induction n with
  | zero =>
    apply (MvPolynomial.isEmptyRingEquiv R (Fin 0)).injective
    rw [RingEquiv.map_zero]
    convert h finZeroElim fun i => i.elim0
  | succ n ih =>
    apply (finSuccEquiv R n).injective
    rw [map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((hs 0).image (C_injective ..).injOn).mono
    rintro _ ⟨r, hr, rfl⟩
    refine ih (s ·.succ) (fun _ ↦ hs _) fun x hx ↦ ?_
    rw [eval_polynomial_eval_finSuccEquiv]
    exact h _ fun i _ ↦ i.cases (by simpa [eval_C] using hr) (by simpa using hx)

/-- Two multivariate polynomials over an integral domain are equal
if they are equal when evaluated anywhere in a box with infinite sides. -/
theorem MvPolynomial.funext_set {σ : Type*} {p q : MvPolynomial σ R} (s : σ → Set R)
    (hs : ∀ i, (s i).Infinite) (h : ∀ x ∈ Set.pi .univ s, eval x p = eval x q) : p = q := by
  classical
  suffices ∀ p, (∀ x ∈ Set.pi .univ s, eval x p = 0) → p = 0 by
    rw [← sub_eq_zero, this (p - q)]
    intro x hx
    simp_rw [map_sub, h x hx, sub_self]
  intro p h
  obtain ⟨n, f, hf, p, rfl⟩ := exists_fin_rename p
  suffices p = 0 by rw [this, map_zero]
  refine funext_fin (s ∘ f) (fun _ => hs _) fun x hx => ?_
  choose y hy using fun i => (hs i).nonempty
  convert h (Function.extend f x y) fun i _ => ?_
  · simp only [eval, eval₂Hom_rename, Function.extend_comp hf]
  · by_cases k : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := k
      rw [hf.extend_apply]; exact hx j (Set.mem_univ _)
    · rw [Function.extend_apply' _ _ _ k]; exact hy i

theorem MvPolynomial.aeval_eq_eval {σ S : Type*} [CommSemiring S] (f : σ → S) :
    (aeval f : MvPolynomial σ S → S) = eval f := rfl

theorem MvPolynomial.hom_eval₂ {σ R S₁ S₂ : Type*} [CommSemiring R] [CommSemiring S₁] [CommSemiring S₂]
    (p : MvPolynomial σ R) (f : R →+* S₁) (φ : S₁ →+* S₂) (g : σ → S₁) :
    φ (p.eval₂ f g) = p.eval₂ (φ.comp f) (fun i => φ (g i)) :=
  map_eval₂Hom f g φ p

end Poly

theorem _root_.MeasureTheory.MeasurePreserving.integrable_comp_of_integrable {α δ F : Type*}
    [MeasurableSpace α] [MeasurableSpace δ] [NormedAddCommGroup F] {μ : Measure α} {ν : Measure δ}
    {g : δ → F} {f : α → δ} (hf : MeasurePreserving f μ ν) (hg : Integrable g ν) :
    Integrable (g ∘ f) μ :=
  (hf.integrable_comp hg.aestronglyMeasurable).mpr hg

theorem _root_.MeasureTheory.Integrable.of_bound {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} [IsFiniteMeasure μ] {f : α → F}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf hfC

/-- A continuous function into any normed space over a second countable space is measurable.
Instance search of Lean 4.19 can run out of steps before it finds the countability of `X`. -/
theorem _root_.Continuous.aestronglyMeasurable' {X F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [NormedAddCommGroup F] {μ : Measure X}
    {f : X → F} (hf : Continuous f) : AEStronglyMeasurable f μ := hf.aestronglyMeasurable

theorem _root_.Matrix.PosSemidef.diag_nonneg {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {i : n} : 0 ≤ A i i := by
  have := hA.2 (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply, apply_ite star] using this

theorem _root_.Matrix.PosSemidef.det_nonneg {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) : 0 ≤ A.det := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun i _ => by simpa using hA.eigenvalues_nonneg i

end GoT
