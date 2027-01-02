import OriginalActualPhysicalWindowJet432
import ActualOldNativePhysicalWindowDecayUnified432
import Mathlib.Tactic
/-! The actual derivative of (10.18)'s exterior residual. Interior
cancellation is the derivative of the actual selected principal solve,
not a declared zero matrix or a new comparison array. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowDefectJet432
open ActualPhysicalWindowResidual851 OriginalActualPhysicalWindowJet432
variable {G:Type} [Fintype G] [DecidableEq G]

def actualDefectJet (A D:Matrix G G ℝ) (O:NativeWindowRoster G) (u:ℝ):Matrix G G ℝ:=
  D*actualRtilde A O u + (A+u•(1:Matrix G G ℝ))*actualRtildeJet A D O u

theorem actual_defect_curve (A:ℝ→Matrix G G ℝ) (D:Matrix G G ℝ)
    (O:NativeWindowRoster G) (u x:ℝ) (hu:0≤u)
    (hA:∀j k,HasDerivAt (fun t=>A t j k) (D j k) x)
    (hpos:∀ᶠt in 𝓝 x,(A t).PosDef)(i j:G):
    HasDerivAt (fun t=>actualDefect (A t) O u j i)
      (actualDefectJet (A x) D O u j i) x:=by
  unfold actualDefect actualDefectJet
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply]
  apply HasDerivAt.sub_const
  rw [←Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  exact ((hA j k).add_const _).mul (actual_window_column_curve A D O u x hu hA hpos i k)

theorem actual_defect_inside_jet_zero (A:ℝ→Matrix G G ℝ) (D:Matrix G G ℝ)
    (O:NativeWindowRoster G) (u x:ℝ) (hu:0≤u)
    (hA:∀j k,HasDerivAt (fun t=>A t j k) (D j k) x)
    (hpos:∀ᶠt in 𝓝 x,(A t).PosDef)(i j:G)(hj:j∈O.patch i):
    actualDefectJet (A x) D O u j i=0:=by
  have hz:∀ᶠt in 𝓝 x,actualDefect (A t) O u j i=0:=
    hpos.mono fun t ht=>actualWindowDefectInside (A t) ht O u hu i j hj
  have h0:HasDerivAt (fun t=>actualDefect (A t) O u j i) 0 x:=
    (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hz
  exact (actual_defect_curve A D O u x hu hA hpos i j).unique h0

end XuGap.OriginalActualPhysicalWindowDefectJet432
#print axioms XuGap.OriginalActualPhysicalWindowDefectJet432.actual_defect_curve
#print axioms XuGap.OriginalActualPhysicalWindowDefectJet432.actual_defect_inside_jet_zero
