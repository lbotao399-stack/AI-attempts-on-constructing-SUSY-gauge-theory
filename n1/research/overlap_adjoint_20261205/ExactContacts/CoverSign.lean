import ExactContacts.CoverGeometry

/-!
# The spin sign on a short path

The sign at its endpoints is determined without a path choice.
The same sign on the two legs of the bilinear contraction cancels.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

def sign (x y : Site (2*n)) : ℂ :=
  ∏ μ : Fin 4, phase (coord x μ) (coord y μ)

theorem sign_refl (x : Site (2*n)) : sign x x = 1 := by
  unfold sign
  exact Finset.prod_eq_one fun μ _ => if_pos (by have := NeZero.ne n; omega)

omit [NeZero n] in
theorem sign_sq (x y : Site (2*n)) : sign x y * sign x y = 1 := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro μ _
  unfold phase
  split <;> simp

theorem phase_next {p q : Fin (2*n)} {r : ℕ} (b : r + 1 < n)
    (a : near p q r ∨ near p (q+1) r) :
    phase p (q+1) = (if q.val + 1 = 2*n then (-1 : ℂ) else 1) * phase p q := by
  have t := (q+1).isLt
  have h := next_val q
  unfold near at a
  unfold phase
  split_ifs <;> try norm_num
  all_goals omega

theorem sign_next (x y : Site (2*n)) (μ : Fin 4) {r : ℕ} (b : r + 1 < n)
    (a : near (coord x μ) (coord y μ) r ∨ near (coord x μ) (coord (advance y μ) μ) r) :
    sign x (advance y μ) = spinSeam y μ * sign x y := by
  rw [coord_increment] at a
  unfold sign
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
    ← Finset.mul_prod_erase _ (fun ν => phase (coord x ν) (coord y ν)) (Finset.mem_univ μ),
    coord_increment,phase_next b a,mul_assoc]
  unfold spinSeam
  congr 2
  refine Finset.prod_congr rfl fun ν t => ?_
  rw [coord_unchanged _ (Finset.mem_erase.mp t).1.symm]

theorem sign_back (x y : Site (2*n)) (μ : Fin 4) {r : ℕ} (b : r + 1 < n)
    (a : near (coord x μ) (coord (advance y μ) μ) r) :
    spinSeam y μ * sign x (advance y μ) = sign x y := by
  rw [sign_next x y μ b (Or.inr a),← mul_assoc]
  unfold spinSeam
  split <;> simp

end ExactContacts.Cover
