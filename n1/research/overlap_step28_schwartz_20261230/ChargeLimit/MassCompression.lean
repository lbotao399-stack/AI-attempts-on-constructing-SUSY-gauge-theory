import ChargeLimit.MassGram
import ChargeLimit.MinorChange

/-! Positive-mass comparison survives both left and right projections,
and is invariant under unitary changes of the Grassmann generators. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor
variable {m : ℝ} {A B R : Matrix n n ℂ}

theorem left (hp : 0 ≤ m) (hl : m ≤ 1) (h : ‖R‖ ≤ 1) (A : Matrix n n ℂ) :
    weight m (R * A) ≤ weight m A := by
  apply weight_mono hp hl
  have he : star A * A - star (R * A) * (R * A) = Aᴴ * (1 - star R * R) * A := by
    rw [star_mul,show Aᴴ = star A from rfl,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact (contraction h).conjTranspose_mul_mul_same A

theorem right (hp : 0 < m) (hl : m ≤ 1) (h : ‖R‖ ≤ 1) (A : Matrix n n ℂ) :
    weight m (A * R) ≤ weight m A := by
  rw [← star_eq hp,star_mul,← star_eq hp A]
  exact left hp.le hl (by rwa [norm_star]) _

lemma compress_le (hp : 0 < m) (hl : m ≤ 1) (p : n) (A : Matrix n n ℂ) :
    weight m (compress p A) ≤ weight m A := by
  have h : ‖Paper.drop p‖ ≤ 1 := energy_iff.mpr (drop_bound p)
  rw [compress,show (Paper.drop p)ᵀ = Paper.drop p from diagonal_transpose _]
  exact (right hp hl h _).trans (left hp.le hl h A)

lemma mass_mono {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ m) (hl : m ≤ 1) (h : ‖A‖ ≤ 1) :
    weight s A ≤ weight m A := by
  have he : gram m A - gram s A = (m^2 - s^2) • (1 - star A * A) := by
    simp only [gram,sub_smul,one_smul,smul_sub]
    abel
  exact norm_mono (gram_positive hs (ht.trans hl) A) (by
    rw [he]
    exact (contraction h).smul (by nlinarith : 0 ≤ m^2 - s^2))

end ChargeLimit.MassBound
