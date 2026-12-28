import XuGap.ContinuumDomain

/-!
# Graded exchange for polynomials of the actual compact field smears
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {A : Type*} [Ring A]

def fieldExchange (p q : Bool) (a b : A) : Prop :=
  a*b = if p && q then -(b*a) else b*a

variable {p q r : Bool} {a b c : A}

theorem fieldExchange.swap (h : fieldExchange p q a b) : fieldExchange q p b a := by
  cases p <;> cases q <;> simp [fieldExchange] at h ⊢ <;> simp [h]

theorem fieldExchange.plus (h : fieldExchange p r a c) (g : fieldExchange p r b c) :
    fieldExchange p r (a+b) c := by
  unfold fieldExchange at *
  rw [add_mul,mul_add,h,g]
  split <;> simp [add_comm]

theorem fieldExchange.scaled [Algebra ℂ A] (h : fieldExchange p q a b) (z : ℂ) :
    fieldExchange p q (z • a) b := by
  unfold fieldExchange at *
  rw [smul_mul_assoc,mul_smul_comm,h]
  split <;> simp

theorem fieldExchange.times (h : fieldExchange p r a c) (g : fieldExchange q r b c) :
    fieldExchange (p ^^ q) r (a*b) c := by
  cases p <;> cases q <;> cases r <;> simp [fieldExchange] at h g ⊢ <;>
    rw [mul_assoc,g] <;> simp only [mul_neg,← mul_assoc,h,neg_mul,neg_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {R : UnitResolution H} {F : ContinuumFields R ι}
    {O W : Set Momentum} {p q : Bool}

/-- Compact smears retain their positions and their actual fermion parity. -/
inductive LocalPolynomial (F : ContinuumFields R ι) (O : Set Momentum) :
    Bool → Module.End ℂ R.smooth → Prop where
  | zero (p : Bool) : LocalPolynomial F O p 0
  | unit : LocalPolynomial F O false 1
  | basic (i : ι) (f : SpaceTest) (hc : HasCompactSupport (⇑f : Momentum → ℂ))
      (hs : tsupport f ⊆ O) : LocalPolynomial F O (F.parity i) (F.smear i f).act
  | add {p a b} : LocalPolynomial F O p a → LocalPolynomial F O p b →
      LocalPolynomial F O p (a+b)
  | scale {p a} (z : ℂ) : LocalPolynomial F O p a → LocalPolynomial F O p (z • a)
  | product {p q a b} : LocalPolynomial F O p a → LocalPolynomial F O q b →
      LocalPolynomial F O (p ^^ q) (a*b)

variable {X Y : Module.End ℂ R.smooth}

theorem LocalPolynomial.spacelike (h : LocalPolynomial F O p X) (k : LocalPolynomial F W q Y)
    (hsep : apart O W) : fieldExchange p q X Y := by
  induction h with
  | zero b => simp [fieldExchange]
  | unit => simp [fieldExchange]
  | basic i f hc hs =>
    induction k with
    | zero b => simp [fieldExchange]
    | unit => simp [fieldExchange]
    | basic j g hd ht =>
      exact F.localPair i j f g hc hd fun x hx y hy => hsep x (hs hx) y (ht hy)
    | add _ _ a b => exact (a.swap.plus b.swap).swap
    | scale z _ a => exact (a.swap.scaled z).swap
    | product _ _ a b => exact (a.swap.times b.swap).swap
  | add _ _ a b => exact a.plus b
  | scale z _ a => exact a.scaled z
  | product _ _ a b => exact a.times b

#print axioms XuGap.fieldExchange.swap
#print axioms XuGap.fieldExchange.plus
#print axioms XuGap.fieldExchange.scaled
#print axioms XuGap.fieldExchange.times
#print axioms XuGap.LocalPolynomial.spacelike

end XuGap
