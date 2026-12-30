import ToVLClaim
import ToVKSlice

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords
variable {T : Theory} {L P : Type} {R : Alphabet L} {M : Motion R} {m : ℕ}
  {A : Chart T M P} {F : Frame A m} {h : List L → ℂ}

theorem ungrade (a : GradedDensity F h) : Density A h := by
  intro p τ j i u
  obtain ⟨ρ,c,b⟩ := a τ j i u
  have z : mark F p i u ≠ 0 :=
    mul_ne_zero (F.nz p) (pow_ne_zero _ Complex.I_ne_zero)
  refine ⟨fun x => (mark F p i u)⁻¹ * ρ (A.label p) x,
    continuousOn_const.mul (c (A.label p)),?_⟩
  intro f k e
  simp_rw [mul_left_comm (f _) (mark F p i u)⁻¹]
  rw [integral_const_mul,← b p f k e,inv_mul_cancel_left₀ z]

theorem pairing {τ : ℝ} (ρ : T.L →ₗ[ℂ] E4 → ℂ)
    (c : ∀ V, ContinuousOn (ρ V) (band τ)) (W : SpaceTest →ₗ[ℂ] Test)
    (k : ∀ g, HasCompactSupport (W g)) (p : ∀ g, tsupport (W g) ⊆ band τ) :
    ∃ B : T.L →ₗ[ℂ] SpaceTest →ₗ[ℂ] ℂ, ∀ V g, B V g = ∫ x, W g x * ρ V x := by
  have e (V : T.L) (g : SpaceTest) : Integrable (fun x => W g x * ρ V x) :=
    available (k g) (p g) (c V)
  let f (V : T.L) : SpaceTest →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ x, W g x * ρ V x
      map_add' := by
        intro g t
        simp only [map_add,SchwartzMap.add_apply,add_mul,integral_add (e V g) (e V t)]
      map_smul' := by
        intro a g
        simp only [map_smul,SchwartzMap.smul_apply,smul_eq_mul,mul_assoc,
          integral_const_mul,RingHom.id_apply] }
  refine ⟨{toFun := f, map_add' := ?_,map_smul' := ?_},fun _ _ => rfl⟩
  · intro V U
    ext g
    change (∫ x, W g x * ρ (V+U) x) = (∫ x, W g x * ρ V x) + (∫ x, W g x * ρ U x)
    simp only [map_add,Pi.add_apply,mul_add,integral_add (e V g) (e U g)]
  intro a V
  ext g
  change (∫ x, W g x * ρ (a • V) x) = a * ∫ x, W g x * ρ V x
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm (W g _) a,integral_const_mul]

#print axioms GapWords.ungrade
#print axioms GapWords.pairing
end GapWords
