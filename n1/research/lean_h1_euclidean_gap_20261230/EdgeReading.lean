import Endpoint

/-!
# The endpoint coefficient is an infimum of even-time readings

The scalar measured here is the absolute connected diagonal reading
multiplied by exp(e) to the full even time. Its limit detects exactly
the closed energy band, with the zero-energy part subtracted.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

def JointSpectrum.edgeReading (e : ℝ) (v : H) (n : ℕ) : ℝ :=
  Real.exp e ^ ((n+1)+(n+1)) *
    ‖⟪v,(S.buffer ^ ((n+1)+(n+1))) v⟫_ℂ - ⟪v,S.cut 0 v⟫_ℂ‖

theorem JointSpectrum.edgeReading_square (e : ℝ) (v : H) (n : ℕ) :
    S.edgeReading e v n =
      ‖(((Real.exp e : ℂ) • (S.buffer - S.cut 0)) ^ (n+1)) v‖ ^ 2 := by
  rw [edgeReading, S.diagonal_square, smul_pow, ContinuousLinearMap.smul_apply,
    norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, pow_add, ← sq]

theorem JointSpectrum.edgeReading_limit {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) (v : H) :
    Tendsto (S.edgeReading e v) atTop (𝓝 (‖(S.cut e - S.cut 0) v‖ ^ 2)) := by
  have t : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have g := ((S.edge_limit he mass v).comp t).norm.pow 2
  simpa only [funext (S.edgeReading_square e v), Function.comp_def] using g

theorem JointSpectrum.edgeReading_inf {e : ℝ} (he : 0 < e)
    (mass : ∀ p ∈ jointSupport S.μ, p = 0 ∨ e^2 ≤ p.1^2 - ‖p.2‖^2) (v : H) :
    IsGLB (range (S.edgeReading e v)) (‖(S.cut e - S.cut 0) v‖ ^ 2) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact S.band_read he.le n v
  · intro b hb
    apply ge_of_tendsto (S.edgeReading_limit he mass v)
    exact .of_forall fun n => hb (mem_range_self n)

#print axioms XuGap.JointSpectrum.edgeReading
#print axioms XuGap.JointSpectrum.edgeReading_square
#print axioms XuGap.JointSpectrum.edgeReading_limit
#print axioms XuGap.JointSpectrum.edgeReading_inf
end XuGap
