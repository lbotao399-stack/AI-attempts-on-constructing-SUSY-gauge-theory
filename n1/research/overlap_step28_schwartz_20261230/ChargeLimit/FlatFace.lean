import ChargeLimit.FlatAverage

/-! Averaging the face derivative over word translations. The
result is an annular test, with exactly one inverse power of R. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

def face (ψ : Profile) (i : Fin 3) := blend (gradient fixed i) ψ

lemma face_annular (b : Average ψ) (i : Fin 3) : Annular (face ψ i) (1/4) := by
  have q := fixed_gradient i
  obtain ⟨hc,hk⟩ := blend_test q.cont q.compact b
  refine ⟨by norm_num,hc,hk,fun z hz => ?_⟩
  unfold face blend
  have he (y : Space) : gradient fixed i (z+y) * ψ y = 0 := by
    rcases le_total (1/8) ‖y‖ with hy|hy
    · rw [b.small _ hy,mul_zero]
    · rw [q.away _ (by linarith [norm_add_le z y] : ‖z+y‖ < 1/2),zero_mul]
  simp only [he,integral_zero]

lemma spread_gradient (hR : 0 < R) (ψ : Profile) (i : Fin 3) (z : Space) :
    (∫ y, gradient (scale fixed R) i (z+y) * spread ψ R y) =
      weight (face ψ i) R z := by
  rw [scaled_gradient (fixed_smooth.differentiable (by simp)),volume_scale _ hR,
    weight,scale,face,blend,← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [spread,weight,scale,smul_add,inv_smul_smul₀ hR.ne']
  field_simp

theorem side_estimate {V : Fin 3 → Current} {a : Fin 3 → ℝ}
    (b : Average ψ) (e : ∀ i, Remote (V i) ρ (2*p) (a i)) :
    SideBound p (boundary (face ψ) V) :=
  boundary_bound (face_annular b) e (by norm_num)

lemma side_local {V : Fin 3 → Current} {a : Fin 3 → ℝ}
    (e : ∀ i, Remote (V i) (1/2) m (a i)) :
    ∀ i, Band (gradient fixed i) (V i) m (a i) :=
  fun i => (fixed_gradient i).band (e i) le_rfl

end ChargeLimit.Flat
