import Recon.Stmt.Lorentz

/-! # The node `TubeLorentz`

`clor B` acts on the imaginary parts by `lorentz B`, and `lorentz B` maps the open forward cone into itself. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The open forward cone is mapped into itself. -/
theorem lorentz_cone (B : SL2) {p : E4} (p0 : 0 < p 0) (hp : ∑ s : Fin 3, p s.succ ^ 2 < p 0 ^ 2) :
    0 < lorentz B p 0 ∧ ∑ s : Fin 3, lorentz B p s.succ ^ 2 < lorentz B p 0 ^ 2 := by
  have sq := Lorentz.lorentz_sq B p
  simp only [spaceSq] at sq
  have c : ∑ s : Fin 3, lorentz B p s.succ ^ 2 < lorentz B p 0 ^ 2 := by linarith
  have ne : lorentz B p 0 ≠ 0 := fun h => by
    rw [h] at c
    have : 0 ≤ ∑ s : Fin 3, lorentz B p s.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  refine ⟨lt_of_le_of_ne ?_ ne.symm, c⟩
  have t := congrArg Complex.re (Lorentz.lorentz_time B p)
  obtain ⟨e0, e1, e2, e3⟩ := Lorentz.mink_entries p
  have hs : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 < p 0 ^ 2 := by simpa [Fin.sum_univ_three] using hp
  have m : 0 < p 0 + p 3 := by
    have := (abs_lt.mp (abs_lt_of_sq_lt_sq (show p 3 ^ 2 < p 0 ^ 2 by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]) p0.le)).1
    linarith
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, e0, e1, e2, e3, star_def, add_re,
    mul_re, add_im, mul_im, ofReal_re, ofReal_im, conj_re, conj_im] at t
  generalize lorentz B p 0 = q at *
  -- complete the square in each row of `B`
  have k (a a' b b' : ℝ) : 0 ≤ ((p 0 + p 3) * a + b * p 1 - b' * p 2) ^ 2 + ((p 0 + p 3) * a' + b * p 2 + b' * p 1) ^ 2 +
      (p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) * (b ^ 2 + b' ^ 2) := by
    have := mul_nonneg (sub_pos.mpr hs).le (add_nonneg (sq_nonneg b) (sq_nonneg b'))
    positivity
  refine nonneg_of_mul_nonneg_right (b := q) (a := p 0 + p 3) ?_ m
  have k0 := k (B.1 0 0).re (B.1 0 0).im (B.1 0 1).re (B.1 0 1).im
  have k1 := k (B.1 1 0).re (B.1 1 0).im (B.1 1 1).re (B.1 1 1).im
  have : 0 ≤ (p 0 + p 3) * (2 * q) := (add_nonneg k0 k1).trans_eq (by rw [t]; ring)
  linarith

/-- The real and imaginary parts of a complex point. -/
def rp (v : Fin 4 → ℂ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => (v ν).re

def ip (v : Fin 4 → ℂ) : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun ν => (v ν).im

theorem clor_eq (B : SL2) {k : ℕ} (z : Fin k → Fin 4 → ℂ) (j μ) :
    clor B z j μ = (lorentz B (rp (z j)) μ : ℂ) + (lorentz B (ip (z j)) μ : ℂ) * I := rfl

theorem clor_im (B : SL2) {k : ℕ} (z : Fin k → Fin 4 → ℂ) (j μ) : (clor B z j μ).im = lorentz B (ip (z j)) μ := by simp [clor_eq]

theorem clor_mul (B C : SL2) {k : ℕ} (z : Fin k → Fin 4 → ℂ) : clor (B * C) z = clor B (clor C z) := by
  funext j μ
  have r : rp (clor C z j) = lorentz C (rp (z j)) := by ext ν; simp [rp, clor]
  have i : ip (clor C z j) = lorentz C (ip (z j)) := by ext ν; simp [ip, clor]
  rw [clor_eq, clor_eq, r, i, Lorentz.lorentz_mul, Lorentz.lorentz_mul]

theorem clor_tube (B : SL2) {k : ℕ} {z : Fin k → Fin 4 → ℂ} (h : z ∈ tube k) : clor B z ∈ tube k := by
  intro i j ij
  obtain ⟨a, b⟩ := h i j ij
  have := lorentz_cone B (p := ip (z j) - ip (z i)) (by simpa [ip] using a) (by simpa [ip] using b)
  simpa [clor_im, map_sub] using this

theorem clor_zero (B : SL2) {k : ℕ} (z : Fin k → Fin 4 → ℂ) :
    (Fin.cons 0 (clor B z) : Fin (k + 1) → Fin 4 → ℂ) = clor B (Fin.cons 0 z) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have r : rp 0 = 0 := by ext; simp [rp]
    have i : ip 0 = 0 := by ext; simp [ip]
    funext μ; simp [clor_eq, r, i]
  · rfl

theorem tubeLorentz : TubeLorentz := by
  refine ⟨fun B k z hz => ?_, fun B C k z => clor_mul B C z⟩
  change Fin.cons 0 (clor B z) ∈ tube (k + 1)
  rw [clor_zero]
  exact clor_tube B hz

end Recon
