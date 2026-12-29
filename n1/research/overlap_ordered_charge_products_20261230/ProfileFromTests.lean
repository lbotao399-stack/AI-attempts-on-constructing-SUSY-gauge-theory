import LocalProfiles

/-!
# Replace all moving-field operator estimates by seminorms of the tests
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {g : ℕ → Test} {n : I → ℕ} {B r : I → ℝ} {S : Set (I → Test)}

def TestCost (p : ℝ) (R : ℕ → ℝ) (g : ℕ → Test) : Prop :=
  ∀ s : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    s.sup (schwartzSeminormFamily ℂ E4 ℂ) (g n) ≤ C * profile p C (R n)

theorem profile_mono {C D : ℝ} (le : C ≤ D)
    (hp : 2 ≤ p) {x : ℝ} (hx : 1 ≤ x) : profile p C x ≤ profile p D x := by
  unfold profile
  have p0 : 0 ≤ p := by linarith
  have l := Real.log_nonneg hx
  have x0 := zero_le_one.trans hx
  gcongr
  exact hx

theorem test_profile (h : Rules T) (a : Schedule p R) (t : TestCost p R g)
    (V : T.L) : (graph T).Profiles p R (fun n => T.field V (g n)) := by
  obtain ⟨N, bound⟩ := h.field_bound V
  intro k
  obtain ⟨b,s,c⟩ := bound k
  obtain ⟨C,hc,d⟩ := t s
  let D := max C (|b| * C)
  have le : C ≤ D := le_max_left _ _
  have hD := hc.trans le
  refine ⟨k+N,D,hD,fun m v => ?_⟩
  apply (c (g m) v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ |b| * (C * profile p C (R m)) := by
      apply mul_le_mul (le_abs_self _) (d m) (apply_nonneg _ _) (abs_nonneg _)
    _ = |b| * C * profile p C (R m) := (mul_assoc _ _ _).symm
    _ ≤ D * profile p D (R m) := by
      have pos := a.one m
      apply mul_le_mul (le_max_right _ _) (profile_mono le a.exponent pos) _ hD
      unfold profile
      have := zero_le_one.trans pos
      positivity

#print axioms LocalCharge.TestCost
#print axioms LocalCharge.profile_mono
#print axioms LocalCharge.test_profile
end LocalCharge
