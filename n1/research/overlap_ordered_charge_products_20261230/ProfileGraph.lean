import RadiusGrowth
import RadiusChoice

/-!
# Polynomial energy bounds for all smaller insertions

The constants and derivative loss can depend on the individual field.
No uniform bound across all dimensions is imposed.
-/
noncomputable section
open Filter
namespace LocalCharge
variable {I E : Type} [AddCommGroup E] [Module ℂ E]

variable {p : ℝ} {R : ℕ → ℝ} {P : Gauge E} {f : Filter I}

def Gauge.Profiles (P : Gauge E) (p : ℝ) (R : ℕ → ℝ) (A : ℕ → Module.End ℂ E) : Prop :=
  ∀ k, ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, ∀ v, P.p k (A n v) ≤ C * profile p C (R n) * P.p l v

theorem Gauge.Profiles.moderate {A : ℕ → Module.End ℂ E} (h : P.Profiles p R A)
    (sched : Schedule p R) {n : I → ℕ} {t : I → ℝ}
    (below : ∀ᶠ i in f, R (n i) ≤ t i) :
    P.Moderate f (fun i => scale p (t i)) (fun i => A (n i)) := by
  intro k
  obtain ⟨l,C,hc,est⟩ := h k
  obtain ⟨m,hm⟩ := profile_bound sched.exponent C hc
  refine ⟨l,m,C,hc,?_⟩
  filter_upwards [below] with i hi v
  have a := sched.one (n i)
  have b := scale_mono sched.exponent (zero_le_one.trans a) hi
  have c := (hm _ a).trans (pow_le_pow_left₀ (Real.exp_pos _).le b m)
  exact (est _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left c hc) (P.nonneg _ _))

theorem fixed_moderate {A : Module.End ℂ E} {B : I → ℝ}
    (h : ∀ k, ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v, P.p k (A v) ≤ C * P.p l v) :
    P.Moderate f B (fun _ => A) := by
  intro k
  obtain ⟨l,C,hc,est⟩ := h k
  exact ⟨l,0,C,hc,Eventually.of_forall fun _ v => by simpa using est v⟩

#print axioms LocalCharge.Gauge.Profiles
#print axioms LocalCharge.Gauge.Profiles.moderate
#print axioms LocalCharge.fixed_moderate
end LocalCharge
