import XuGap.MovingSite
import XuGap.FirstDescent

/-!
# The common scalar and Ferrara–Zumino descent at the point
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

/-- The scalar in the anomaly is a single even field on all real tests. -/
structure PointScalar (F : PointMultiplet G V τ) (s : V) : Prop where
  even : SingleParity F false s
  scalar : ∀ f, F.smear f false s = (F.fz f).scalar

variable {s : V} (h : PointScalar F s)

include h in
theorem PointScalar.closed (i : Fin 2) : F.bar i s = 0 := by
  apply F.detects
  intro f t
  cases t
  · rw [F.hbar,map_zero,h.even f,map_zero]
  · rw [F.hbar,map_zero,Bool.not_true,h.scalar,(F.fz f).dotted_scalar]

include h in
theorem PointScalar.polar_closed (z : WeylPair) : F.rightHook.q z s = 0 := by
  simp only [HookFrame.q,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,h.closed,smul_zero,add_zero]

include h in
theorem PointScalar.first (i j : Fin 2) :
    F.bar 1 ((-1/(2*F.cX)) • F.bar 0 (F.J i j)) = F.deriv i j s := by
  apply F.detects
  intro f t
  cases t
  · simp only [F.hbar,map_smul,F.hJ,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,F.hd,h.scalar]
    rw [← F.common f]
    simpa only [FZ.a,FZ.c₁,map_smul] using (F.fz f).first_descent i j
  · simp only [F.hbar,map_smul,F.hJ,Bool.not_true,Bool.not_false,if_true,
      F.hd,map_zero,smul_zero]
    rw [show F.smear f true s = 0 from h.even f,map_zero]

include h in
theorem PointScalar.minus (i : Fin 2) :
    (-1/(2*F.cX)) • F.bar 0 (F.J i 1) =
    (1/2:ℂ) • F.Q i s + (-1/(2*F.cX)) • F.bar 1 (F.J i 0) := by
  apply F.detects
  intro f t
  cases t
  · simp only [F.hbar,map_smul,F.hJ,F.hQ,map_add,Bool.not_true,Bool.not_false,if_true,
      show F.smear f true s = 0 from h.even f,map_zero,smul_zero,add_zero]
  · simp only [F.hbar,map_smul,F.hJ,F.hQ,map_add,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,h.scalar]
    rw [← F.common f]
    exact (F.fz f).minus_component i

#print axioms XuGap.PointScalar.closed
#print axioms XuGap.PointScalar.polar_closed
#print axioms XuGap.PointScalar.first
#print axioms XuGap.PointScalar.minus

end XuGap
