import HarperBounds
import HarperForm

/-! Periodic endpoint and puncture for the exact Harper weights. -/
set_option autoImplicit false
noncomputable section
open YM.CF Real
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux.Harper

variable {h : ℝ} {n : ℕ}

def phase (h : ℝ) := cartanPhase (h/2) (0,0)
def pt (h : ℝ) (i : Fin (n+1)) : ℝ := i.val * h
def operator (n : ℕ) (h : ℝ) := planeL (clockD n (phase h)) (cycleS n)

theorem phase_re (h : ℝ) (i : Fin (n+1)) :
    (phase h ^ i.val).re = cos (pt h i) := by
  have e : phase h = Complex.exp (-(h:ℂ) * Complex.I) := by
    simp [phase,cartanPhase]
    congr 1
    ring
  rw [e,← Complex.exp_nat_mul,show (i.val:ℂ) * (-(h:ℂ) * Complex.I) =
      ((-pt h i : ℝ):ℂ) * Complex.I by simp [pt,mul_assoc],Complex.exp_ofReal_mul_I_re,cos_neg]

theorem successor (per : (n+1:ℝ)*h = 2*π) (i : Fin (n+1)) :
    pt h (i+1) = pt h i + h ∨ pt h (i+1) = 0 ∧ pt h i + h = 2*π := by
  unfold pt
  rw [Fin.val_add_one]
  split
  · subst i
    right
    rw [Nat.cast_zero,zero_mul,Fin.val_last]
    exact ⟨rfl,by linarith⟩
  left
  push_cast
  ring

theorem predecessor (per : (n+1:ℝ)*h = 2*π) (i : Fin (n+1)) :
    pt h (i-1) = pt h i - h ∨ pt h i = 0 ∧ pt h (i-1) = 2*π - h := by
  have s := successor per (i-1)
  rw [sub_add_cancel] at s
  rcases s with k|⟨k,u⟩
  · exact Or.inl (by linarith)
  exact Or.inr ⟨k,by linarith⟩

theorem pt_bounds (pos : 0 < h) (per : (n+1:ℝ)*h = 2*π) (i : Fin (n+1)) :
    0 ≤ pt h i ∧ pt h i < 2*π := by
  rw [pt,← per]
  have lt : (i.val:ℝ) < (n:ℝ)+1 := by exact_mod_cast i.isLt
  exact ⟨by positivity,mul_lt_mul_of_pos_right lt pos⟩

theorem full (pos : 0 < h) (small : h ≤ 16/1000) (per : (n+1:ℝ)*h = 2*π)
    (u : Fin (n+1) → ℂ) :
    49/100*h * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ operator n h *ᵥ u).re := by
  apply matrix_bound _ _ (fun i => weight h (pt h i))
  · exact fun _ => (Real.exp_pos _).le
  · exact fun _ e => False.elim ((Real.exp_pos _).ne' e)
  intro i _
  have forward : weight h (pt h (i+1)) = weight h (pt h i + h) := by
    rcases successor per i with a|⟨a,b⟩
    · rw [a]
    rw [a,b,weight,weight,cos_two_pi,cos_zero]
  have backward : weight h (pt h (i-1)) = weight h (pt h i - h) := by
    rcases predecessor per i with a|⟨a,b⟩
    · rw [a]
    rw [a,b,weight,weight,cos_two_pi_sub,zero_sub,cos_neg]
  rw [forward,backward,phase_re]
  exact row_ground pos small _

theorem puncture (pos : 0 < h) (small : h ≤ 16/1000) (per : (n+1:ℝ)*h = 2*π)
    (u : Fin (n+1) → ℂ) (zu : u 0 = 0) :
    146/100*h * (star u ⬝ᵥ u).re ≤ (star u ⬝ᵥ operator n h *ᵥ u).re := by
  have nn (i : Fin (n+1)) : 0 ≤ sin (pt h i / 2) := by
    obtain ⟨a,b⟩ := pt_bounds pos per i
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  apply matrix_bound _ _ (fun i => cutWeight h (pt h i))
  · exact fun i => mul_nonneg (Real.exp_pos _).le (nn i)
  · intro i e
    by_cases iz : i = 0
    · rwa [iz]
    have p : 0 < (i.val:ℝ) := by
      exact_mod_cast (show 0 < i.val by exact Nat.pos_of_ne_zero (fun e => iz (Fin.ext e)))
    have px : 0 < pt h i := mul_pos p pos
    have sx := sin_pos_of_pos_of_lt_pi (show 0 < pt h i / 2 by linarith)
      (by linarith [(pt_bounds pos per i).2])
    exact False.elim ((mul_pos (Real.exp_pos _) sx).ne' e)
  intro i fi
  have forward : cutWeight h (pt h (i+1)) = cutWeight h (pt h i + h) := by
    rcases successor per i with a|⟨a,b⟩
    · rw [a]
    rw [a,b,cutWeight,cutWeight,show 2*π/2 = π by ring,zero_div,sin_zero,sin_pi,mul_zero,mul_zero]
  have backward : cutWeight h (pt h (i-1)) = cutWeight h (pt h i - h) := by
    rcases predecessor per i with a|⟨a,_⟩
    · rw [a]
    simp [cutWeight,a] at fi
  rw [forward,backward,phase_re]
  exact row_cut pos small _ (nn i)
#print axioms phase_re
#print axioms successor
#print axioms predecessor
#print axioms pt_bounds
#print axioms full
#print axioms puncture
end Actual1655.EvenFlux.Harper
