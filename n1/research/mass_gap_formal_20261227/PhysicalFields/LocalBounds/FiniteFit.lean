import LocalBounds.WilsonModes
import XuGap.DirectionalMatch
/-! Local finite-dimensional fits for a measured scalar family.
Agreement of separated probes up to o(1) fixes every normed
linear readout up to o(1), with no norm on the field space. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V W I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n : ℕ} {c : Fin n → ℝ → ℂ} {a b : Fin n → ℂ}
    {X Y : Fin n → V} {P : Separated I V}

def Compose.fixedImage (A : ℝ → V) : Prop :=
  ∃ (E : Submodule ℂ V) (_ : FiniteDimensional ℂ E), ∀ t, A t ∈ E

def Compose.probeFit (P : Separated I V) (T : I → ℝ → ℂ) (A : ℝ → V) : Prop :=
  ∀ j, Tendsto (fun t => T j t - P.eval j (A t)) atTop (𝓝 0)

def Compose.localFit (P : Separated I V) (T : I → ℝ → ℂ) : Prop :=
  ∃ A : ℝ → V, fixedImage A ∧ probeFit P T A

variable {A B : ℝ → V} {T : I → ℝ → ℂ}

theorem Compose.fixed_image_add (a : fixedImage A) (b : fixedImage B) :
    fixedImage (fun t => A t + B t) := by
  obtain ⟨E,hE,e⟩ := a
  obtain ⟨F,hF,f⟩ := b
  exact ⟨E ⊔ F,inferInstance,fun t => Submodule.mem_sup.mpr ⟨_,e t,_,f t,rfl⟩⟩

theorem Compose.fixed_image_smul (a : fixedImage A) (r : ℂ) :
    fixedImage (fun t => r • A t) := by
  obtain ⟨E,hE,e⟩ := a
  exact ⟨E,hE,fun t => E.smul_mem r (e t)⟩

theorem Compose.fixed_image_sub (a : fixedImage A) (b : fixedImage B) :
    fixedImage (fun t => A t - B t) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using fixed_image_add a (fixed_image_smul b (-1))

theorem Compose.word_image {U : Type} (M : AngularWord P U) (u : U) :
    fixedImage (M.localSum u) := by
  let E := Submodule.span ℂ (Set.range (M.field u))
  exact ⟨E,FiniteDimensional.span_of_finite ℂ (Set.finite_range _),
    fun t => E.sum_mem fun i _ => E.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))⟩

theorem Compose.word_fit {U : Type} (M : AngularWord P U) (u : U) :
    probeFit P (M.test u) (M.localSum u) := by
  intro j
  simpa only [AngularWord.localSum,map_sum,map_smul] using M.rem u j

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem Compose.separated_norm (P : Separated I V) (a : fixedImage A)
    (small : ∀ j, Tendsto (fun t => P.eval j (A t)) atTop (𝓝 0))
    (l : V →ₗ[ℂ] H) : Tendsto (fun t => l (A t)) atTop (𝓝 0) := by
  obtain ⟨E,hE,e⟩ := a
  let L : E →ₗ[ℂ] (I → ℂ) := (LinearMap.pi P.eval).comp E.subtype
  have inj : Function.Injective L := fun _ _ h =>
    Subtype.ext (P.detects fun j => congrFun h j)
  let R := LinearEquiv.ofInjective L inj
  let J : LinearMap.range L →ₗ[ℂ] H := (l.comp E.subtype).comp R.symm.toLinearMap
  let f (t : ℝ) : E := ⟨A t,e t⟩
  haveI := LinearMap.finiteDimensional_range L
  have lim : Tendsto (fun t => R (f t)) atTop (𝓝 0) := by
    apply tendsto_subtype_rng.mpr
    exact tendsto_pi_nhds.mpr small
  have k := (J.continuous_of_finiteDimensional.tendsto 0).comp lim
  rw [map_zero] at k
  refine k.congr' (Eventually.of_forall fun t => ?_)
  change l ((R.symm (R (f t))) : V) = l (A t)
  rw [R.symm_apply_apply]

theorem Compose.fit_norm (a : fixedImage A) (b : fixedImage B)
    (u : probeFit P T A) (v : probeFit P T B) (l : V →ₗ[ℂ] H) :
    Tendsto (fun t => l (A t) - l (B t)) atTop (𝓝 0) := by
  have small (j : I) : Tendsto (fun t => P.eval j (A t - B t)) atTop (𝓝 0) := by
    have k := (v j).sub (u j)
    rw [sub_zero] at k
    refine k.congr' (Eventually.of_forall fun t => ?_)
    simp only [map_sub]
    abel_nf
  simpa only [map_sub] using separated_norm P (fixed_image_sub a b) small l

#print axioms XuGap.Compose.fixed_image_add
#print axioms XuGap.Compose.fixed_image_smul
#print axioms XuGap.Compose.fixed_image_sub
#print axioms XuGap.Compose.word_image
#print axioms XuGap.Compose.word_fit
#print axioms XuGap.Compose.separated_norm
#print axioms XuGap.Compose.fit_norm
end XuGap
