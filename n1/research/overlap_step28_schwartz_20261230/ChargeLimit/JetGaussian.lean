import ChargeLimit.JetGlobal

/-! Bound the scaled Gaussian integral on a finite product of Haar factors. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

def scale (E : Type) [Fintype E] (β : ℝ) := Real.sqrt β ^ dim E

lemma scale_nonneg (E : Type) [Fintype E] (β : ℝ) : 0 ≤ scale E β := by
  unfold scale
  positivity

lemma scaled_upper (E : Type) [Fintype E] (hk : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    scale E β * (∫ x, Real.exp (-(κ*β) * Gibbs.distSq x 1) ∂law E) ≤ C := by
  obtain ⟨M,hm,hm'⟩ := Gibbs.upper hk
  obtain ⟨d,K,hd,hk',he⟩ := Gibbs.Volume.cubic_upper
  have hp : 0 < M := zero_lt_one.trans_le hm
  refine ⟨(M*K)^Fintype.card E,by positivity,?_⟩
  filter_upwards [Laplace.scales hd] with β hβ
  obtain ⟨hb,r,hr,ha,hg⟩ := hβ
  have hx : Real.sqrt β * r = 1 := by
    have hh : (Real.sqrt β*r)^2 = 1^2 := by rw [mul_pow,Real.sq_sqrt hb.le,hg,one_pow]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hh
  have hu := (hm' _ _ hb hr hg).trans (mul_le_mul_of_nonneg_left (he _ hr ha) hp.le)
  rw [scale,Gibbs.product,Asymptotic.dimension,Nat.mul_comm,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (by positivity) (Gibbs.gaussian_pos _))
  apply (mul_le_mul_of_nonneg_left hu (show 0 ≤ Real.sqrt β ^ 3 by positivity)).trans
  exact le_of_eq (by rw [show Real.sqrt β^3 * (M*(K*r^3)) = (Real.sqrt β*r)^3*(M*K) by ring,hx,one_pow,one_mul])

end ChargeLimit.ThermalJet
