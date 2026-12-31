import ChargeLimit.CubeMeasure

/-! A prescribed pattern of coincidences. Every independent argument
occurs, so restriction in this direction preserves Schwartz decay. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {m : ℕ} {p : Fin m → Fin k}

def repeatSlots (p : Fin m → Fin k) : Points k →L[ℝ] Points m :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (p i)

theorem repeat_norm (hp : Function.Surjective p) (x : Points k) :
    ‖repeatSlots p x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    fun i => norm_le_pi_norm x (p i)) ?_
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  obtain ⟨i,rfl⟩ := hp j
  exact norm_le_pi_norm (repeatSlots p x) i

theorem repeat_isometry (hp : Function.Surjective p) : Isometry (repeatSlots p) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,repeat_norm hp]

def restrict (hp : Function.Surjective p) :
    𝓢(Points m,ℂ) →L[ℂ] 𝓢(Points k,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (repeatSlots p).hasTemperateGrowth
    (repeat_isometry hp).antilipschitz

lemma restrict_apply (hp : Function.Surjective p) (f : 𝓢(Points m,ℂ)) (x : Points k) :
    restrict hp f x = f (fun i => x (p i)) := rfl

def diagonal : 𝓢(Points 2,ℂ) →L[ℂ] 𝓢(Points 1,ℂ) :=
  restrict (p:=fun _ => 0) (fun _ => ⟨0,Subsingleton.elim _ _⟩)

lemma diagonal_apply (f : 𝓢(Points 2,ℂ)) (x : Points 1) :
    diagonal f x = f (fun _ => x 0) := rfl

theorem diagonal_integral (f : 𝓢(Points 2,ℂ)) :
    (∫ x, diagonal f x) = ∫ y : Paper.Space, f (fun _ => y) := by
  rw [← (volume_preserving_funUnique (Fin 1) Paper.Space).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) Paper.Space).measurableEmbedding]
  rfl

end ChargeLimit.Cubes
