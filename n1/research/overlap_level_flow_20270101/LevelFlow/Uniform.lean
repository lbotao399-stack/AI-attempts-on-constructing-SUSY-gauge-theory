import LevelFlow.Price

/-! An explicit sufficient margin for the inverse on the full finite product. The pivot proof does not require this stronger margin. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
namespace LevelFlow

variable {V : ℕ → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, NormedSpace ℂ (V n)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
variable {T : Tests X V} {B : Family V X} {s : ℕ}
variable {b : ℕ → ℂ} {H : ∀ n, Module.End ℂ (V n)} {ε C : ℝ}
variable {ι : Type} [Fintype ι] {d : ℕ}

theorem Five.matrix (p : Five T B b H ε s) (a : d ≤ s)
    (x : Rows V ι d) :
    ‖stripped T B b ι d x - action H ι d x‖ ≤ ceiling ι d * ε * ‖x‖ := by
  have v : 0 ≤ ceiling ι d := zero_le_one.trans (baseline ι d)
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg v p.nonneg) (norm_nonneg _))).mpr
  intro i
  rw [mul_assoc]
  exact (p.whole_row a x i).trans
    (mul_le_mul_of_nonneg_right (at_most i) (mul_nonneg p.nonneg (norm_nonneg _)))

theorem Five.small (p : Five T B b H ε s) (c : 0 ≤ C)
    (k : C * (ceiling ι d * ε) ≤ 1/2) : C * ε ≤ 1/2 :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left p.nonneg (baseline ι d)) c).trans k

theorem Five.inverse (p : Five T B b H ε s) (r : Reference H C s)
    (c : 0 ≤ C) (k : C * (ceiling ι d * ε) ≤ 1/2)
    (u : ∀ n, 0 < n → n ≤ d → b n ≠ 0)
    (h : T.works B s) (a : d ≤ s) (x : Rows V ι d) :
    ‖baseInv T B h a b ι x‖ ≤ 2 * C * ‖x‖ := by
  have e := bounded_inverse (M := stripped T B b ι d) (a := (1 : ℂ))
    c (r.rows c a) (fun y => by rw [one_smul]; exact p.matrix a y) k (baseInv T B h a b ι x)
  rwa [norm_one,mul_one,strip_right T B h a b u] at e

end LevelFlow

#print axioms LevelFlow.Five.matrix
#print axioms LevelFlow.Five.small
#print axioms LevelFlow.Five.inverse
