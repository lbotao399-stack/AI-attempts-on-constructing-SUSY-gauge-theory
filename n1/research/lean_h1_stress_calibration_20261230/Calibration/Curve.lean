import Calibration.Slope

/-! Interpolation and exact minimization with three positive arguments. A zero quadratic coefficient is allowed. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress

structure Curve where
  a : ℝ
  b : ℝ
  c : ℝ

def quad (p : Curve) (r : ℝ) : ℝ := p.a * r^2 + 2 * p.b * r + p.c

def interpolate (u v w : ℝ) : Curve :=
  ⟨(w-2*v+u)/2,(-5*u+8*v-3*w)/4,3*u-3*v+w⟩

theorem recover_curve (p : Curve) :
    interpolate (quad p 1) (quad p 2) (quad p 3) = p := by
  cases p
  unfold interpolate quad
  congr 1 <;> ring

def minimumScale (p : Curve) : ℝ := -p.b / p.a

def residual (p : Curve) : ℝ := p.c - p.b^2 / p.a

def convexData (p : Curve) : Prop := 0 ≤ p.a ∧ (p.a = 0 → p.b = 0)

theorem remainder_eq {p : Curve} (h : convexData p) (r : ℝ) :
    quad p r = residual p + p.a * (r - minimumScale p)^2 := by
  by_cases ha : p.a = 0
  · simp [quad,residual,ha,h.2 ha]
  unfold quad residual minimumScale
  field_simp
  ring

theorem optimal {p : Curve} (h : convexData p) :
    quad p (minimumScale p) = residual p := by
  rw [remainder_eq h,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]

theorem residual_le {p : Curve} (h : convexData p) (r : ℝ) :
    residual p ≤ quad p r := by
  rw [remainder_eq h]
  exact le_add_of_nonneg_right (mul_nonneg h.1 (sq_nonneg _))

def plus (p q : Curve) : Curve := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩

theorem plus_eval (p q : Curve) (r : ℝ) :
    quad (plus p q) r = quad p r + quad q r := by
  unfold quad plus
  ring

theorem plus_convex {p q : Curve} (hp : convexData p) (hq : convexData q) :
    convexData (plus p q) := by
  refine ⟨add_nonneg hp.1 hq.1,fun h => ?_⟩
  change p.a + q.a = 0 at h
  change p.b + q.b = 0
  rw [hp.2 (by linarith [hp.1,hq.1]),hq.2 (by linarith [hp.1,hq.1]),add_zero]

#print axioms XuGap.Calibration.Curve
#print axioms XuGap.Calibration.quad
#print axioms XuGap.Calibration.interpolate
#print axioms XuGap.Calibration.recover_curve
#print axioms XuGap.Calibration.minimumScale
#print axioms XuGap.Calibration.residual
#print axioms XuGap.Calibration.convexData
#print axioms XuGap.Calibration.remainder_eq
#print axioms XuGap.Calibration.optimal
#print axioms XuGap.Calibration.residual_le
#print axioms XuGap.Calibration.plus
#print axioms XuGap.Calibration.plus_eval
#print axioms XuGap.Calibration.plus_convex

end XuGap.Calibration
