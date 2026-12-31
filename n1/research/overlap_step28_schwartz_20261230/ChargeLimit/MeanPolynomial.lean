import ChargeLimit.Interpolate
import ChargeLimit.MomentAverage
import ChargeLimit.ShortProbe

/-! The same eleven-dimensional lift works on raw averaged
Wightman moments. The linear functional may include multiplication
on the left by a testing polynomial. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical.Moment
open Monomials

abbrev Cuts := ∀ R : QuantumTheory, ℕ → Op R

def nested (J K : Cuts) (n : ℕ) (l : Paper.Field) (f : Test) : Family :=
  fun R => doubleAt (J R) (K R) n l f

def plus (α : Fin 2) (z y : ℂ) : Cuts := fun R => leftTest R z y α
def minus (α : Fin 2) (z y : ℂ) : Cuts := fun R => rightTest R z y α

lemma plus_split (α : Fin 2) (z y : ℂ) :
    plus α z y = z • plus α 1 0 + y • plus α 0 1 :=
  funext fun R => split_left R z y α

lemma minus_split (α : Fin 2) (z y : ℂ) :
    minus α z y = star z • minus α 1 0 + star y • minus α 0 1 :=
  funext fun R => split_right R z y α

variable (M : Functional) (n : ℕ) (l : Paper.Field) (f : Test)

lemma nested_expansion (J L K H : Cuts) (x y a b : ℂ) :
    M (nested (x • J + y • L) (a • K + b • H) n l f) =
      x*a*M (nested J K n l f) + x*b*M (nested J H n l f) +
      y*a*M (nested L K n l f) + y*b*M (nested L H n l f) := by
  have he : nested (x • J + y • L) (a • K + b • H) n l f =
      x • (a • nested J K n l f + b • nested J H n l f) +
      y • (a • nested L K n l f + b • nested L H n l f) := by
    funext T
    simp only [nested,Pi.add_apply,Pi.smul_apply,doubleAt]
    rw [twice_first,twice_right,twice_right]
  rw [he]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

lemma mixed_rule (α β : Fin 2) (D : Family) :
    Rule .mixed fun z y _ t => M (nested (plus α z y) (minus β z y) n l f - t • D) := by
  let F (J K : Cuts) := M (nested J K n l f)
  refine (Rule.mixed (F (plus α 1 0) (minus β 1 0)) (F (plus α 1 0) (minus β 0 1))
    (F (plus α 0 1) (minus β 1 0)) (F (plus α 0 1) (minus β 0 1)) (M D)).congr ?_
  intro z y w t
  rw [map_sub,map_smul,smul_eq_mul,plus_split α z y,minus_split β z y,nested_expansion]

lemma pure_rule (α β : Fin 2) :
    Rule .pure fun z y _ _ => M (nested (plus α z y) (plus β z y) n l f) := by
  let F (J K : Cuts) := M (nested J K n l f)
  refine (Rule.second (F (plus α 1 0) (plus β 1 0))
    (F (plus α 1 0) (plus β 0 1) + F (plus α 0 1) (plus β 1 0))
    (F (plus α 0 1) (plus β 0 1))).congr ?_
  intro z y _ _
  rw [plus_split α z y,plus_split β z y,nested_expansion]
  unfold F
  ring

def kind : Slot → Kind
  | .div _ | .single _ _ => .linear
  | .mixed _ _ _ => .mixed
  | .pure _ _ _ => .pure

theorem operator_rule (s : Slot) :
    Rule (kind s) fun z y w t => M (operator n f z y w t s) := by
  cases s with
  | div α =>
    let D (z y : ℂ) : Family := fun T => divCurrent T z y α f
    refine (Rule.first (M (D 1 0)) (M (D 0 1)) 0).congr ?_
    intro z y w t
    have he : D z y = z • D 1 0 + y • D 0 1 := funext fun T => split_div T z y α f
    change M (D z y) = _
    rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_zero,sub_zero]
  | single α b =>
    let D (z y : ℂ) : Family := fun T => singleAt T z y α n b f
    refine (Rule.first (M (D 1 0)) (M (D 0 1)) (M (rhs 1 α b f))).congr ?_
    intro z y w t
    have he : D z y = z • D 1 0 + y • D 0 1 := funext fun T => split_single T z y α n b f
    have hr : rhs w α b f = w • rhs 1 α b f := by funext R; cases b <;> simp [rhs,varied]
    change M (D z y - rhs w α b f) = _
    simp only [he,hr,map_sub,map_add,map_smul,smul_eq_mul]
  | mixed α β l =>
    refine (mixed_rule M n l f α β (fun R => driftField R (mixedWeight α β) l f)).congr ?_
    intro z y w t
    apply congrArg M
    funext T
    simp only [operator,Pi.sub_apply,Pi.smul_apply,nested,plus,minus]
  | pure α β l =>
    refine (pure_rule M n l f α β).congr ?_
    intro z y w t
    apply congrArg M
    funext T
    simp only [operator,nested,plus]

theorem operator_row (s : Slot) :
    Row fun z y w t => M (operator n f z y w t s) :=
  (operator_rule M n f s).toRow

end ChargeLimit.Physical.Moment
