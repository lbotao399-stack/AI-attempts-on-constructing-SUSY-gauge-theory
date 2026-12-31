import ChargeLimit.PlaquettePositive
import ChargeLimit.ContactCoincident

/-! The determinant of every principal two-by-two minor is positive.
This gives a strict correlation inequality, and the sharp-cutoff
diagonal bound then controls every entry. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

lemma gram_diag (β : ℝ) (hc : IsCutoff c) (p : Square N) :
    gram N β c p p = measured β c p.1 p.2.val.1 p.2.val.2 := by
  rw [gram_apply,mean,← transfer (entry_cont p p) β hc,← Haar.mass_eq N β hc]
  simp only [entry_diag]
  rfl

lemma gram_offsite (β : ℝ) (c : SU2 → ℝ) {p q : Square N} (hne : p.1 ≠ q.1) :
    gram N β c p q = 0 := by
  simp [gram_apply,mean,entry_formula,hne]

lemma gram_symm (β : ℝ) (c : SU2 → ℝ) (p q : Square N) :
    gram N β c p q = gram N β c q p := by rw [gram_apply,entry_symm,← gram_apply]

theorem strict (β : ℝ) (hc : IsCutoff c) {p q : Square N} (hp : p ≠ q) :
    gram N β c p q ^ 2 < gram N β c p p * gram N β c q q := by
  let e : Fin 2 → Square N := ![p,q]
  have he : Function.Injective e := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [e,hp,Ne.symm hp]
  have hd := ((positive N β hc).submatrix he).det_pos
  rw [det_fin_two] at hd
  change 0 < gram N β c p p * gram N β c q q - gram N β c p q * gram N β c q p at hd
  rw [gram_symm β c q p,← sq] at hd
  exact sub_pos.mp hd

lemma diag_bound (β : ℝ) (hc : IsCutoff c) (p : Square N) :
    gram N β c p p ≤ (1/1000:ℝ)^2 := by
  rw [gram_diag β hc]
  exact measured_le hc β p.1 p.2.property.ne

theorem bounded (β : ℝ) (hc : IsCutoff c) (p q : Square N) :
    |gram N β c p q| ≤ (1/1000:ℝ)^2 := by
  have hd (r : Square N) : 0 < gram N β c r r := (positive _ β hc).diag_pos
  by_cases h : p = q
  · rw [h,abs_of_pos (hd q)]
    exact diag_bound _ hc _
  have hh := (strict β hc h).le.trans
    (mul_le_mul (diag_bound β hc p) (diag_bound β hc q) (hd q).le (sq_nonneg _))
  rw [← sq] at hh
  exact (sq_le_sq.mp hh).trans_eq (abs_of_nonneg (sq_nonneg _))

end ChargeLimit.Plaquette
