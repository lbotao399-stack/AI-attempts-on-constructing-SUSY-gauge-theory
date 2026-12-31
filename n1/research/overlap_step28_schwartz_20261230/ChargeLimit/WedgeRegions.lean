import ChargeLimit.ComplexBoost
import ChargeLimit.PointKernel

/-! Two opposite real Jost regions, cut out by strict inequalities
in the boost plane. Each pair is spacelike. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Wedge
open Ordered
variable {k : ℕ}

def region (k : ℕ) (b : Bool) : Set (Points k) :=
  {x | ∀ i j, i < j → |x i 3 - x j 3| < way b * (x i 2 - x j 2)}

lemma region_open (k : ℕ) (b : Bool) : IsOpen (region k b) := by
  simp only [region,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

lemma separated {b : Bool} {x : Points k} (hx : x ∈ region k b)
    {i j : Fin k} (hij : i < j) :
    lorentzForm (x i-x j) (x i-x j) < 0 := by
  have h := hx i j hij
  have hq := pow_lt_pow_left₀ h (abs_nonneg _) (show 2 ≠ 0 by decide)
  rw [sq_abs,mul_pow,show way b^2 = 1 by rw [sq,way_sq],one_mul] at hq
  simp [lorentzForm,metric,Fin.sum_univ_four]
  nlinarith [sq_nonneg (x i 0 - x j 0),sq_nonneg (x i 1 - x j 1)]

def rev {α : Type*} (f : Fin k → α) : Fin k → α := fun i => f i.rev

lemma rev_rev {α : Type*} (f : Fin k → α) : rev (rev f) = f := by
  funext i
  simp [rev]

lemma way_flip (b : Bool) : way (!b) = -way b := by cases b <;> simp [way]

lemma quarter_flip (b : Bool) : quarter (!b) = -quarter b := by
  simp [quarter,way_flip]

lemma rev_region {b : Bool} {x : Points k} (hx : x ∈ region k b) :
    rev x ∈ region k (!b) := by
  intro i j hij
  have h := hx j.rev i.rev (Fin.rev_lt_rev.mpr hij)
  rw [rev,rev,abs_sub_comm,way_flip]
  exact h.trans_eq (by ring)

def mirror (x : Points k) : Points k := fun i => WithLp.toLp 2
  ![x i 0,x i 1,-x i 2,-x i 3]

lemma mirror_region {b : Bool} {x : Points k} (hx : x ∈ region k b) :
    mirror x ∈ region k (!b) := by
  intro i j hij
  change |-x i 3 - -x j 3| < way (!b) * (-x i 2 - -x j 2)
  rw [neg_sub_neg,abs_sub_comm,way_flip]
  exact (hx i j hij).trans_eq (by ring)

def turn (b : Bool) (x : Points k) := move (quarter b) (shifted 0 x)

lemma mirror_turn (b : Bool) (x : Points k) : turn (!b) (mirror x) = turn b x := by
  funext i μ
  fin_cases μ <;> simp [turn,move,motion,mirror,shifted,cosh_quarter,sinh_quarter,way_flip]

lemma mirror_rev (x : Points k) : rev (mirror x) = mirror (rev x) := rfl

end ChargeLimit.Wedge
