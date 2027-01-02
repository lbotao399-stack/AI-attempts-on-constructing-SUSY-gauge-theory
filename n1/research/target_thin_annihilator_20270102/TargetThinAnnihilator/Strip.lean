import TargetThinAnnihilator.Middle

/-! Excision acts as a coordinate mask on both indices of the skew matrix. This also records intersections when blocks overlap. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem excise_mul (s : List n) (Y W : Grass n) :
    excise s (Y * W) = excise s Y * excise s W := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [excise_cons, ih, map_mul, excise_cons, excise_cons]

theorem drop_full (i : n) (s : List n) (Y : Grass n) :
    Paper.subst (Paper.drop i) (full s Y) = full s (Paper.subst (Paper.drop i) Y) := by
  induction s generalizing Y with
  | nil => rfl
  | cons j s ih =>
    change Paper.subst (Paper.drop i) (full s (retain j Y)) =
      full s (retain j (Paper.subst (Paper.drop i) Y))
    rw [ih, drop_retain]

theorem excise_full (s t : List n) (Y : Grass n) :
    excise s (full t Y) = full t (excise s Y) := by
  induction s with
  | nil => rfl
  | cons j s ih => rw [excise_cons, ih, drop_full, excise_cons]

def strip (s : List n) (B : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j => if i ∈ s ∨ j ∈ s then 0 else B i j

theorem strip_cons (i : n) (s : List n) (B : Matrix n n ℂ) :
    strip (i :: s) B = (Paper.drop i)ᵀ * strip s B * Paper.drop i := by
  ext j k
  have h : (Paper.drop i)ᵀ = Paper.drop i := by
    ext a b
    by_cases he : a = b
    · subst b
      rfl
    · simp [Paper.drop, he, Ne.symm he]
  rw [h]
  unfold Paper.drop
  rw [mul_diagonal, diagonal_mul]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [strip, hj, hk]

theorem excise_gauss (s : List n) (B : Matrix n n ℂ) :
    excise s (gaussianOn B) = gaussianOn (strip s B) := by
  induction s with
  | nil =>
    have h : strip [] B = B := by ext i j; simp [strip]
    rw [h]
    rfl
  | cons j s ih => rw [excise_cons, ih, gaussian_subst, strip_cons]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.excise_mul
#print axioms TargetThinAnnihilator.drop_full
#print axioms TargetThinAnnihilator.excise_full
#print axioms TargetThinAnnihilator.strip
#print axioms TargetThinAnnihilator.strip_cons
#print axioms TargetThinAnnihilator.excise_gauss
