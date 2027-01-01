import XuGap.WeylActions

/-!
# The anomaly multiplet for real test functions, Xu §4 and Appendix B.1

All fields below are the smearings against the same arbitrary real test.
Reality of the vector current exchanges the two spinor slots. The
conjugate constraint is a consequence of the first one and adjointness.
There is no assertion about products of point distributions.
-/

noncomputable section

namespace XuGap

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H}

/-- Adjointness as an equality of forms on the common domain. -/
def CoreAdjoint (X Y : Module.End ℂ D) : Prop := ∀ x y, ⟪X x,y⟫_ℂ = ⟪x,Y y⟫_ℂ

variable {X Y Z W : Module.End ℂ D}

theorem CoreAdjoint.unique (h : CoreAdjoint X Y) (k : CoreAdjoint X Z) : Y = Z := by
  apply LinearMap.ext
  intro y
  have e : ⟪Y y - Z y,Y y - Z y⟫_ℂ = 0 := by
    rw [inner_sub_right, ← h, ← k, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp e)

theorem CoreAdjoint.mul (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (X * Z) (W * Y) := by
  intro x y
  rw [Module.End.mul_apply, Module.End.mul_apply, h, k]

theorem CoreAdjoint.sub (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (X - Z) (Y - W) := by
  intro x y
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, k]

theorem CoreAdjoint.even (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (gradedAction X false Z) (-gradedAction Y false W) := by
  rw [gradedAction_even, gradedAction_even, neg_sub]
  exact (h.mul k).sub (k.mul h)

theorem CoreAdjoint.scalar_add (h : CoreAdjoint X Y) (c z : ℂ) :
    CoreAdjoint (c • X + z • 1) (conj c • Y + conj z • 1) := by
  intro x y
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [h x y]

/-- The anomaly lowest component at one real smear. The scalar offset
already includes the integral of the test. -/
def anomaly (c z : ℂ) (X : Module.End ℂ D) : Module.End ℂ D := c • X + z • 1

/-- Xu's physical premises. 0, 1 on dotted slots mean +, −. In this
frame the FZ equation is q j − q' l = Q X_an. -/
structure FZ (S : Superalgebra D) where
  cX : ℂ
  nonzero : cX ≠ 0
  offset : ℂ
  scalar : Module.End ℂ D
  scalarStar : Module.End ℂ D
  adjoint : CoreAdjoint scalar scalarStar
  J : Fin 2 → Fin 2 → Module.End ℂ D
  reality : ∀ i j, CoreAdjoint (J i j) (J j i)
  chiral : ∀ i, gradedAction (S.bar i) false scalar = 0
  constraint : ∀ i, S.dotted 1 false (J i 0) - S.dotted 0 false (J i 1) =
    S.undotted i false (anomaly cX offset scalar)

variable {S : Superalgebra D} (F : FZ S)

theorem FZ.physical (i : Fin 2) :
    gradedAction (S.bar 1) false (F.J i 0) - gradedAction (S.bar 0) false (F.J i 1) =
    gradedAction (S.Q i) false (anomaly F.cX F.offset F.scalar) := by
  have e := F.constraint i
  simp only [Superalgebra.dotted, Superalgebra.undotted, rotatedAction, LinearMap.smul_apply,
    ← smul_sub] at e
  exact smul_right_injective _ (Complex.exp_ne_zero _) e

theorem FZ.conjugate (i : Fin 2) :
    S.undotted 1 false (F.J 0 i) - S.undotted 0 false (F.J 1 i) =
      S.dotted i false (anomaly (conj F.cX) (conj F.offset) F.scalarStar) := by
  have b (j : Fin 2) : CoreAdjoint (S.bar j) (S.Q j) := S.adj_bar j
  have a : CoreAdjoint (S.Q i) (S.bar i) := S.adj i
  have left := ((b 1).even (F.reality i 0)).sub ((b 0).even (F.reality i 1))
  rw [F.physical i] at left
  have right := a.even (F.adjoint.scalar_add F.cX F.offset)
  have e := left.unique right
  rw [← neg_sub', neg_inj] at e
  simp only [Superalgebra.dotted, Superalgebra.undotted, rotatedAction, LinearMap.smul_apply,
    ← smul_sub, e, anomaly]

theorem FZ.dotted_scalar (i : Fin 2) : S.dotted i false F.scalar = 0 := by
  simp only [Superalgebra.dotted, rotatedAction, LinearMap.smul_apply, F.chiral, smul_zero]

theorem FZ.component (i : Fin 2) :
    S.dotted 1 false (F.J i 0) - S.dotted 0 false (F.J i 1) =
      F.cX • S.undotted i false F.scalar := by
  rw [F.constraint]
  simp only [anomaly, map_add, map_smul, Superalgebra.undotted, rotatedAction_one,
    smul_zero, add_zero]

end XuGap
