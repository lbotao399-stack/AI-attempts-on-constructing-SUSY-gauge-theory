import ExactContacts.GaugeSlice
import ExactContacts.GaugePlaquette
import ExactContacts.TraceSites

/-!
# The complete ordered site pair is invariant, including distinct colours at one site
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

omit [NeZero n] in
section
variable (g : Site n → SU2) (D : Op n) (x y : Site n)

theorem site_minor :
    (∑ k : Fin 3, ∑ l : Fin 3, minor D (x,k) (y,l)) =
      (colorSlice D x 0 x 0).trace * (colorSlice D y 0 y 0).trace -
      (colorSlice D x 0 y 0 * colorSlice D y 0 x 0).trace -
      (colorSlice D x 1 y 0 * colorSlice D y 0 x 1).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,colorSlice,Finset.sum_mul_sum,
    minor,first,second,Finset.sum_sub_distrib,mul_comm]

theorem sum_invariant :
    (∑ k : Fin 3, ∑ l : Fin 3, twoWeight (gaugeConj g D) (x,k) (y,l)) =
    (∑ k : Fin 3, ∑ l : Fin 3, twoWeight D (x,k) (y,l)) := by
  simp only [twoWeight,← Finset.mul_sum,← Complex.re_sum,gaugeConj_mass,gaugeConj_projection,
    site_minor,slice_trace,slice_product]
end

variable (b : Geometry) (g : Site b.n → SU2) (A : Config b.n)
    {β : ℝ} (e : twistedGauge β A ≠ 0)

include e in
theorem site_invariant :
    XuGap.MagneticGrid.siteWeight (gaugeMove g A) = XuGap.MagneticGrid.siteWeight A := by
  funext x y
  have h : twistedGauge β (gaugeMove g A) ≠ 0 := (twisted_invariant g A β).trans_ne e
  simp only [XuGap.MagneticGrid.siteWeight,native_entry b e,native_entry b h,
    ← gaugeConj_overlap,sum_invariant]

end ExactContacts.Marked
