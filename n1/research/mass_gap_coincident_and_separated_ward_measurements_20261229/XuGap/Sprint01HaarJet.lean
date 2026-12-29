import XuGap.Sprint01ProjectedSource
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The undivided physical Haar jet on the original register

Use the live slot factor t as coordinate near 1, so m=1-t². Only the
constant and linear terms of exp(m M) are needed. The two Haar inputs
are the vanishing value and first derivative of the physical insertion.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Filter Topology
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

namespace Rows
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (p : Ω → Rows)

structure SummableRows : Prop where
  f : Integrable (fun u => (p u).F) μ
  q : Integrable (fun u => (p u).Q) μ
  r : Integrable (fun u => (p u).R) μ
  s : Integrable (fun u => (p u).S) μ
  d : Integrable (fun u => (p u).D) μ

def total : Rows :=
  ⟨∫ u, (p u).F ∂μ, ∫ u, (p u).Q ∂μ, ∫ u, (p u).R ∂μ,
   ∫ u, (p u).S ∂μ, ∫ u, (p u).D ∂μ⟩

theorem fieldIntegral (h : SummableRows μ p) (r : ℂ) :
    Integrable (fun u => (p u).field r) μ ∧
    (∫ u, (p u).field r ∂μ) = (total μ p).field r := by
  have h₀ : Integrable (fun u => -(p u).F) μ := h.f.neg
  have h₁ : Integrable (fun u => -(p u).F + r^2*(p u).Q) μ := h₀.add (h.q.const_mul (r^2))
  have h₂ : Integrable (fun u => -(p u).F + r^2*(p u).Q - r*(p u).R) μ := h₁.sub (h.r.const_mul r)
  have h₃ : Integrable (fun u => -(p u).F + r^2*(p u).Q - r*(p u).R - r*(p u).S) μ := h₂.sub (h.s.const_mul r)
  refine ⟨h₃.sub h.d, ?_⟩
  unfold field
  rw [integral_sub h₃ h.d, integral_sub h₂ (h.s.const_mul r),
    integral_sub h₁ (h.r.const_mul r), integral_add h₀ (h.q.const_mul (r^2))]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, integral_neg, integral_const_mul, total]

def jet (x dx : Rows) (m : ℂ) : Rows :=
  ⟨x.F+m*dx.F, x.Q+m*dx.Q, x.R+m*dx.R, x.S+m*dx.S, x.D+m*dx.D⟩

theorem jetTangent (x dx : Rows) : Tangent (jet x dx) dx := by
  have aux (a b : ℂ) : HasDerivAt (fun m : ℂ => a + m*b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const b).const_add a
  exact ⟨aux _ _, aux _ _, aux _ _, aux _ _, aux _ _⟩

theorem jetZero (x dx : Rows) : jet x dx 0 = x := by
  cases x
  simp [jet]

def insertion (x dx : Rows) (t : ℂ) :=
  t^2 * x.field (t^2) + (1-t^2) * (t^2 * dx.field (t^2))

theorem jetRead (x dx : Rows) (t : ℂ) :
    insertion x dx t = -(t^2 * (jet x dx (1-t^2)).raw (1-(1-t^2))) := by
  simp only [insertion, field, raw, jet]
  ring

theorem jetBalance (x dx : Rows) (h : insertion x dx 1 = 0)
    (hd : HasDerivAt (insertion x dx) 0 1) :
    dx.active = x.opposite + x.farPrime dx := by
  rw [jetRead] at h
  simp only [one_pow, sub_self, sub_zero, jetZero, one_mul, neg_eq_zero] at h
  have hr := rawDerivative (jetTangent x dx)
  have ht := (hasDerivAt_id' (1:ℂ)).pow 2
  have hm : HasDerivAt (fun t : ℂ => 1-t^2) (-2) 1 := by
    simpa using ht.const_sub 1
  rw [show (0:ℂ) = (fun t : ℂ => 1-t^2) 1 by norm_num] at hr
  have hc := hr.comp 1 (show HasDerivAt (fun t : ℂ => 1-t^2) (-2) 1 from hm)
  have hu := (ht.mul hc).neg
  rw [show insertion x dx =
      fun t => -(t^2 * (jet x dx (1-t^2)).raw (1-(1-t^2))) from funext (jetRead x dx)] at hd
  have hz := hd.unique hu
  simp only [Function.comp_apply, one_pow, sub_self, sub_zero, jetZero, h,
    mul_zero, zero_add, one_mul] at hz
  linear_combination -1/2 * hz

end Rows
end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.Rows.SummableRows
#print axioms XuGap.Sprint01.Rows.total
#print axioms XuGap.Sprint01.Rows.fieldIntegral
#print axioms XuGap.Sprint01.Rows.jet
#print axioms XuGap.Sprint01.Rows.jetTangent
#print axioms XuGap.Sprint01.Rows.jetZero
#print axioms XuGap.Sprint01.Rows.insertion
#print axioms XuGap.Sprint01.Rows.jetRead
#print axioms XuGap.Sprint01.Rows.jetBalance
