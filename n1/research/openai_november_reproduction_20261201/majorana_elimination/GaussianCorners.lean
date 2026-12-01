import YM.QCD.Grass.Schur
import Mathlib.Tactic.Module

noncomputable section
namespace YM.QCD.Grass

variable {A V : Type*} [Fintype A] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

private lemma segment_norm {a b : V} {t k : ℝ} (ht : |t| ≤ 1)
    (hp : ‖a+b‖ ≤ k) (hm : ‖a-b‖ ≤ k) : ‖a+t • b‖ ≤ k := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  have pos : 0 ≤ (1+t)/2 := by linarith
  have neg : 0 ≤ (1-t)/2 := by linarith
  have e : a+t • b = ((1+t)/2) • (a+b) + ((1-t)/2) • (a-b) := by module
  rw [e]
  calc
    _ ≤ ‖((1+t)/2) • (a+b)‖ + ‖((1-t)/2) • (a-b)‖ := norm_add_le ..
    _ = ((1+t)/2) * ‖a+b‖ + ((1-t)/2) * ‖a-b‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg pos, abs_of_nonneg neg]
    _ ≤ ((1+t)/2) * k + ((1-t)/2) * k :=
      add_le_add (mul_le_mul_of_nonneg_left hp pos) (mul_le_mul_of_nonneg_left hm neg)
    _ = k := by ring

/-- Ordered factors after the root skew form is put in paired coordinates. -/
def pairWord : List (Alg A) → (ℕ → ℝ) → Alg A
  | [], _ => 1
  | p :: ps, t => (1 + t 0 • p) * pairWord ps (fun j => t (j+1))

/-- The same ordered products with independently chosen extreme amplitudes. -/
def pairCorners : List (Alg A) → Set (Alg A)
  | [] => {1}
  | p :: ps => {x | ∃ y ∈ pairCorners ps, x = (1+p)*y ∨ x = (1-p)*y}

/-- The coefficient norm of any real-linear retained reading is bounded by its
values on invertible paired corners when the pair amplitudes vary in [-1,1].
The magnitude of the corner amplitude can be included in each p. -/
lemma paired_reading_le_of_corners (read : Alg A →ₗ[ℝ] V) (pairs : List (Alg A))
    (t : ℕ → ℝ) (ht : ∀ j, |t j| ≤ 1) (leftFactor : Alg A) {k : ℝ}
    (bound : ∀ x ∈ pairCorners pairs, ‖read (leftFactor*x)‖ ≤ k) :
    ‖read (leftFactor * pairWord pairs t)‖ ≤ k := by
  induction pairs generalizing t leftFactor with
  | nil => exact bound 1 (by simp [pairCorners])
  | cons p ps ih =>
    let tail := fun j => t (j+1)
    have endBound (e : Alg A) (h : e = 1+p ∨ e = 1-p) :
        ‖read ((leftFactor*e)*pairWord ps tail)‖ ≤ k := by
      apply ih tail (fun j => ht (j+1))
      intro y hy
      rw [mul_assoc]
      apply bound
      exact ⟨y, hy, h.elim (fun he => Or.inl (by rw [he])) (fun he => Or.inr (by rw [he]))⟩
    have hp := endBound (1+p) (Or.inl rfl)
    have hm := endBound (1-p) (Or.inr rfl)
    simp only [mul_add, mul_sub, mul_one, add_mul, sub_mul, map_add, map_sub] at hp hm
    have mixed := segment_norm (ht 0) hp hm
    simpa only [pairWord, ← mul_assoc, mul_add, mul_one, mul_smul_comm,
      add_mul, smul_mul_assoc, map_add, map_smul, tail] using mixed

end YM.QCD.Grass
#print axioms YM.QCD.Grass.paired_reading_le_of_corners
