import SparseRunning.Radial

/-! A scalar test for excluding trace zero. Both the sampled radii and the test pair may be chosen before checking the two scalar requirements. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

def TraceTest (d : ℕ) (a : ℕ → ℂ) : Prop :=
  Blocks d a ∧ ¬ Small a

theorem excludes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ) {F E : ℝ → V}
    {h γ C : ℝ} (p : 0 < h) (g : 0 < γ)
    (hE : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖E r‖ ≤ C * r ^ γ)
    (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F ((r⁻¹ : ℝ) • (M (F r) + E r)) r)
    {d : ℕ} (hd : Module.finrank ℂ V ≤ d)
    (test : TraceTest d (fun m => ℓ (F (radius h m)))) : False := by
  haveI := FiniteDimensional.complete ℂ V
  obtain ⟨A,hA⟩ := sampled M p g hE hF
  exact test.2 (component A ℓ hA (restrict_blocks test.1 hd))

theorem blocks_of_limit {a : ℕ → ℂ} (lim : Tendsto a atTop (𝓝 0)) (d : ℕ) :
    Blocks d a :=
  ⟨id,tendsto_id,fun k _ => lim.comp (tendsto_add_atTop_nat k)⟩

theorem killed {a : ℕ → ℂ} (ha : Small a) (k : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^k) * ‖a n‖) atTop (𝓝 0) := by
  obtain ⟨C,ρ,p,q,m⟩ := ha
  have t : Tendsto (fun n : ℕ => (n:ℝ)^k * ρ^n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_pos p])
  have v := t.const_mul C
  rw [mul_zero] at v
  refine squeeze_zero (fun n => by positivity) ?_ v
  intro n
  exact (mul_le_mul_of_nonneg_left (m n) (by positivity : (0:ℝ) ≤ (n:ℝ)^k)).trans
      (le_of_eq (by ring))

theorem lower {a : ℕ → ℂ} {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {ε : ℝ} (he : 0 < ε) {k : ℕ}
    (h : ∀ᶠ n in atTop, ε ≤ ((p n:ℝ)^k) * ‖a (p n)‖) : ¬ Small a := by
  intro m
  exact not_le.mpr he (ge_of_tendsto ((killed m k).comp hp) h)

end SparseRunning

#print axioms SparseRunning.excludes
#print axioms SparseRunning.blocks_of_limit
#print axioms SparseRunning.killed
#print axioms SparseRunning.lower
