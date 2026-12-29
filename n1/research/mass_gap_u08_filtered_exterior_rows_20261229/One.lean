import ExteriorRead.Parity
import ExteriorRead.Heights

/-! The measured column, including all occupations at the retained
cutoff. The test radius R is independent of the number of heights. -/

namespace ExteriorRead
open Matrix

variable {ι α β κ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype κ]

noncomputable def single (X : Matrix α ι ℂ) {R : ℝ} (P : Frame κ ι R) : ℝ :=
  ∑ k, ‖col X P k‖

theorem single_nonneg (X : Matrix α ι ℂ) {R : ℝ} (P : Frame κ ι R) :
    0 ≤ single X P := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem on_single (V : Matrix α ι ℂ) (B : Matrix ι β ℂ) (K J : Matrix β β ℂ)
    [DecidableEq β] {m d u v R : ℝ} (P : Frame κ β R) (hm : 0 ≤ m)
    (hk : K + Kᴴ = (2 * (m : ℂ)) • (K * Kᴴ))
    (hj : J * Jᴴ = 1) (S : Split V (V*(B*K*Bᴴ)) d u v)
    (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    m * single (V * (B*K*J)) P ^ 2 ≤ 2*d*R^2*u*v := by
  apply (mul_le_mul_of_nonneg_left (column_sum _ P) hm).trans
  have h := mul_le_mul_of_nonneg_left (uncut_price V B K J hk hj S hd hu hv) (sq_nonneg R)
  linarith

/-- A deterministic comparison for passing the mass factor through
the integral. With b = β ρ one can take t = R sqrt(2 d β / a). -/
theorem compare_single {m d R u v x t b : ℝ} (hm : 0 < m) (ht : 0 ≤ t)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : m*x^2 ≤ 2*d*R^2*u*v) (hc : 2*d*R^2*b ≤ m*t^2) :
    2*b*x ≤ t * (b*u+v) := by
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg (2*b))
  have h₂ := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4*b*u*v by positivity)
  have h₃ := mul_nonneg (show 0 ≤ m*t^2 by positivity) (sq_nonneg (b*u-v))
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem physical_one {a ρ β R d t : ℝ} (ha : 0 < a)
    (ht : t^2 = R^2*(2*d*β/a)) :
    2*d*R^2*(β*ρ) ≤ a*ρ*t^2 := by
  rw [ht]
  exact le_of_eq (by field_simp; ring)

end ExteriorRead

#print axioms ExteriorRead.single
#print axioms ExteriorRead.single_nonneg
#print axioms ExteriorRead.on_single
#print axioms ExteriorRead.compare_single
#print axioms ExteriorRead.physical_one
