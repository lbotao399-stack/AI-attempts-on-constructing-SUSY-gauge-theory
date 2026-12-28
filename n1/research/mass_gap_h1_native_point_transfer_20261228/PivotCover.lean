import D4Bridge.PivotIdeal

/-! Three charts suffice to clear conjugate denominators. The mixed products follow by squaring before applying the determinant identity. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {X : Type} (R : Subalgebra ℂ (X → ℂ))

def validPivot (f h : X → ℂ) : Prop := h ∈ R ∧ clearAt R h f

variable {R} {f x y a b c d : X → ℂ}

theorem pivot_add (e : validPivot R f x) (h : validPivot R f y) :
    validPivot R f (x+y) :=
  ⟨R.add_mem e.1 h.1,combine_pivots R e.1 h.1 e.2 h.2⟩

theorem pivot_mul (ha : a ∈ R) (e : validPivot R f x) : validPivot R f (a*x) :=
  ⟨R.mul_mem ha e.1,pivot_factor R ha e.2⟩

theorem pivot_sub (e : validPivot R f x) (h : validPivot R f y) :
    validPivot R f (x-y) := by
  simpa [sub_eq_add_neg] using pivot_add e (pivot_mul (R.neg_mem R.one_mem) h)

theorem mixed_pivot (ha : a ∈ R) (hb : b ∈ R) (h : validPivot R f (a*b + c*d))
    (p : validPivot R f (a*d)) (q : validPivot R f (c*b)) :
    validPivot R f (a*b) := by
  have r := pivot_sub (pivot_mul (R.mul_mem ha hb) h)
    (pivot_mul p.1 q)
  rw [show a*b*(a*b+c*d)-a*d*(c*b) = (a*b)^2 by ring] at r
  obtain ⟨n,e⟩ := r.2
  exact ⟨R.mul_mem ha hb,2*n,by rwa [pow_mul]⟩

theorem three_pivots (ha : a ∈ R) (hy : y ∈ R)
    {r s t u : X → ℂ} (hr : r ∈ R) (hs : s ∈ R) (ht : t ∈ R) (hu : u ∈ R)
    (e : a*r+x*s = 1) (k : b*t+y*u = 1)
    (p : validPivot R f (a*b)) (q : validPivot R f (x*y))
    (z : validPivot R f ((a+x)*(b+y))) : f ∈ R := by
  have j := pivot_sub (pivot_sub z p) q
  rw [show (a+x)*(b+y)-a*b-x*y = a*y+x*b by ring] at j
  have i := mixed_pivot ha hy j p q
  have l := pivot_sub j i
  rw [add_sub_cancel_left] at l
  have v := pivot_add (pivot_add (pivot_mul (R.mul_mem hr ht) p) (pivot_mul (R.mul_mem hr hu) i))
    (pivot_add (pivot_mul (R.mul_mem hs ht) l) (pivot_mul (R.mul_mem hs hu) q))
  rw [show r*t*(a*b)+r*u*(a*y)+(s*t*(x*b)+s*u*(x*y)) =
    (a*r+x*s)*(b*t+y*u) by ring,e,k,one_mul] at v
  exact pivot_unity R v.2

#print axioms XuGap.NativeSchwartz.validPivot
#print axioms XuGap.NativeSchwartz.pivot_add
#print axioms XuGap.NativeSchwartz.pivot_mul
#print axioms XuGap.NativeSchwartz.pivot_sub
#print axioms XuGap.NativeSchwartz.mixed_pivot
#print axioms XuGap.NativeSchwartz.three_pivots
end XuGap.NativeSchwartz
