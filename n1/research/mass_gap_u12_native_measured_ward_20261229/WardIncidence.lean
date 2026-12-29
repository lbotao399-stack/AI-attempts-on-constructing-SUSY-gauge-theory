import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel

/-!
# One external Grassmann letter

The argument list is a list of *incidences*. Equal test rows at distinct
positions are allowed. Coefficients are in left order. The recursion
retains the whole list minus the chosen incidence at each step.
-/

noncomputable section
namespace XuGap.Measured

variable {I R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]

/-- Left exterior multiplication by a scalar-valued one-form. -/
def mark (a : I → R) (u : List I → E) : List I → E
  | [] => 0
  | i :: l => a i • u l - mark a (fun k => u (i :: k)) l

theorem mark_local (a : I → R) {u v : List I → E} (l : List I)
    (h : ∀ k : List I, k.length < l.length → u k = v k) :
    mark a u l = mark a v l := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    rw [mark, mark, h l (by simp)]
    congr 1
    exact ih fun k hk => h (i :: k) (by simpa)

theorem mark_add (a : I → R) (u v : List I → E) (l : List I) :
    mark a (fun k => u k + v k) l = mark a u l + mark a v l := by
  induction l generalizing u v with
  | nil => simp [mark]
  | cons i l ih =>
    rw [mark, mark, mark, smul_add, ih (fun k => u (i :: k)) (fun k => v (i :: k))]
    abel

theorem mark_sub (a : I → R) (u v : List I → E) (l : List I) :
    mark a (fun k => u k - v k) l = mark a u l - mark a v l := by
  induction l generalizing u v with
  | nil => simp [mark]
  | cons i l ih =>
    rw [mark, mark, mark, smul_sub, ih (fun k => u (i :: k)) (fun k => v (i :: k))]
    abel

theorem mark_const_zero (a : I → R) (l : List I) :
    mark a (fun _ => (0 : E)) l = 0 := by
  induction l <;> simp_all [mark]

theorem mark_neg (a : I → R) (u : List I → E) (l : List I) :
    mark a (fun k => -u k) l = -mark a u l := by
  simpa only [mark_const_zero, zero_sub] using mark_sub a (fun _ => 0) u l

theorem mark_smul (a : I → R) (b : R) (u : List I → E) (l : List I) :
    mark a (fun k => b • u k) l = b • mark a u l := by
  induction l generalizing u with
  | nil => simp [mark]
  | cons i l ih =>
    rw [mark, mark, smul_sub, smul_comm (a i) b, ih (fun k => u (i :: k))]

theorem mark_map (a : I → R) (T : E →ₗ[R] F) (u : List I → E) (l : List I) :
    T (mark a u l) = mark a (fun k => T (u k)) l := by
  induction l generalizing u with
  | nil => simp [mark]
  | cons i l ih => rw [mark, mark, map_sub, map_smul, ih]

theorem mark_swap (a b : I → R) (u : List I → E) (l : List I) :
    mark a (mark b u) l = -mark b (mark a u) l := by
  induction l generalizing u with
  | nil => simp [mark]
  | cons i l ih =>
    simp only [mark, mark_sub, mark_smul]
    rw [ih (fun k => u (i :: k))]
    abel

/-- The grade sign. A recursive definition avoids requiring scalar
structure on the values. -/
def grade (u : List I → E) : List I → E
  | [] => u []
  | i :: l => - grade (fun k => u (i :: k)) l

theorem grade_sign (u : List I → E) (l : List I) :
    grade u l = if l.length % 2 = 0 then u l else -u l := by
  induction l generalizing u with
  | nil => simp [grade]
  | cons i l ih =>
    rw [grade, ih, List.length_cons]
    split_ifs <;> first | rfl | exact neg_neg _ | omega

theorem mark_grade (a : I → R) (u : List I → E) (l : List I) :
    mark a (grade u) l = -grade (mark a u) l := by
  induction l generalizing u with
  | nil => simp [mark, grade]
  | cons i l ih =>
    rw [mark, grade, neg_neg]
    simp only [grade, mark, mark_neg]
    rw [ih (fun k => u (i :: k))]
    simp only [grade_sign]
    split_ifs <;> simp
    abel

theorem grade_head (u : List I → E) (i : I) (l : List I) :
    grade u (i :: l) = - (if l.length % 2 = 0 then u (i :: l) else -u (i :: l)) := by
  rw [grade, grade_sign]

theorem grade_pow (R : Type*) [CommRing R] [Module R E] (u : List I → E) (l : List I) :
    grade u l = (-1 : R) ^ l.length • u l := by
  induction l generalizing u with
  | nil => simp [grade]
  | cons i l ih => rw [grade, ih, List.length_cons, pow_succ, mul_neg_one, neg_smul]

#print axioms XuGap.Measured.mark
#print axioms XuGap.Measured.mark_local
#print axioms XuGap.Measured.mark_add
#print axioms XuGap.Measured.mark_sub
#print axioms XuGap.Measured.mark_const_zero
#print axioms XuGap.Measured.mark_neg
#print axioms XuGap.Measured.mark_smul
#print axioms XuGap.Measured.mark_map
#print axioms XuGap.Measured.mark_swap
#print axioms XuGap.Measured.grade
#print axioms XuGap.Measured.grade_sign
#print axioms XuGap.Measured.mark_grade
#print axioms XuGap.Measured.grade_head
#print axioms XuGap.Measured.grade_pow

end XuGap.Measured
