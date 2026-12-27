import XuGap.HookCartesian

/-!
# Adjoint of the two odd actions on the common domain
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V] {F : PointMultiplet G V τ}
    {X Y Z W : Module.End ℂ D}

theorem CoreAdjoint.add (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (X + Z) (Y + W) := by
  intro x y
  rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,h,k]

theorem CoreAdjoint.odd (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) :
    CoreAdjoint (gradedAction X true Z) (gradedAction Y true W) := by
  rw [gradedAction_odd,gradedAction_odd,add_comm (Y*W)]
  exact (h.mul k).add (k.mul h)

theorem CoreAdjoint.factor (h : CoreAdjoint X Y) (c : ℂ) :
    CoreAdjoint (c • X) (conj c • Y) := by
  intro x y
  rw [LinearMap.smul_apply,LinearMap.smul_apply,inner_smul_left,inner_smul_right,h]

theorem CoreAdjoint.phased_pair {A B : Module.End ℂ D}
    (h : CoreAdjoint X Y) (k : CoreAdjoint Z W) (l : CoreAdjoint A B) :
    CoreAdjoint (rotatedAction X true (rotatedAction Z false A))
      (rotatedAction Y true (rotatedAction W false B)) := by
  have a := (h.odd (k.even l)).factor Complex.I
  simp only [map_neg,Complex.conj_I,neg_smul,smul_neg,neg_neg] at a
  simp only [rotatedAction,LinearMap.smul_apply,map_smul,smul_smul,descentPhase_sq]
  exact a

/-- Adjoint on fields is tested on each real smearing and each parity separately. -/
structure FieldDagger (F : PointMultiplet G V τ) (L : V →ₛₗ[starRingEnd ℂ] V) : Prop where
  adj : ∀ f t v, CoreAdjoint (F.smear f t v) (F.smear f t (L v))
  derivative : ∀ i j v, L (F.deriv i j v) = F.deriv j i (L v)

variable {L : V →ₛₗ[starRingEnd ℂ] V} (h : FieldDagger F L)

include h in
theorem FieldDagger.current (i j : Fin 2) :
    L (F.J i j) = F.J j i := by
  apply F.detects
  intro f t
  apply (h.adj f t _).unique
  cases t <;> simp only [F.hJ,Bool.false_eq_true,if_false,if_true]
  · exact (F.fz f).reality i j
  intro x y
  simp

include h in
theorem FieldDagger.pair (b k i j : Fin 2) :
    L (F.Q b (F.bar k (F.J i j))) = F.bar b (F.Q k (F.J j i)) := by
  apply F.detects
  intro f t
  apply (h.adj f t _).unique
  cases t <;> simp only [F.hQ,F.hbar,F.hJ,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_false,if_true,map_zero]
  · exact CoreAdjoint.phased_pair (G.adj b) (G.adj_bar k) ((F.fz f).reality i j)
  intro x y
  simp

#print axioms XuGap.CoreAdjoint.add
#print axioms XuGap.CoreAdjoint.odd
#print axioms XuGap.CoreAdjoint.factor
#print axioms XuGap.CoreAdjoint.phased_pair
#print axioms XuGap.FieldDagger.current
#print axioms XuGap.FieldDagger.pair

end XuGap
