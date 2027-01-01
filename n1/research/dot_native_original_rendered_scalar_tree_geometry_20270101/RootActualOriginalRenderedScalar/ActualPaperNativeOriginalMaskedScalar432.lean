import ActualPaperNativeOriginalScalarReset432
import ActualPaperNativeRootedLocusIndependent432

/-! Original finite rooted mask accounting on arbitrary arrays. The
scalar part of each root is counted only on its actual pingS event.
This never identifies a U-dependent masked scalar with a constant v. -/
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Lat YM.CF.Skye YM.CF.Scree YM.CF.Pastry YM.CF.Fock YM.CF.Tulip YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical BigOperators Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 900000
variable {n:Side}

theorem actualPaperNativeOriginalNumbEAdd432(t:ℝ)(D:Support (More n))(F G:InkD n)(U:Pane n):
    numbE t D (F+G) U=numbE t D F U+numbE t D G U:=by
  unfold numbE
  by_cases h:pingS t D U
  · simp [h]
  · simp [h]

theorem actualPaperNativeOriginalExponentAdd432(b:BudgetPoint)(F G:RegBudget n)(U:Pane n):
    exponentL b (F+G) U=exponentL b F U+exponentL b G U:=by
  unfold exponentL
  simp_rw [Pi.add_apply,actualPaperNativeOriginalNumbEAdd432,Finset.sum_add_distrib]

/-- Actual root scalar price with literal strict mask; no healthy
boundary identification or gauge-independence assumption. -/
def actualPaperNativeOriginalMaskedScalarSum432(b:BudgetPoint)
    (s:Hub n→Pane n→ℝ)(U:Pane n):ℝ:=
  ∑ X:Hub n,if pingS b.threshold X.val.2 U then s X U else 0

theorem actualPaperNativeOriginalMaskedScalarExponent432(b:BudgetPoint)
    (s:Hub n→Pane n→ℝ)(U:Pane n):
    exponentL b (fun X U=>actualPaperNativeLocusMold432 n (s X U)) U=
      algebraMap ℝ (Cipher n) (actualPaperNativeOriginalMaskedScalarSum432 b s U):=by
  unfold exponentL actualPaperNativeOriginalMaskedScalarSum432 numbE
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro X _
  by_cases h:pingS b.threshold X.val.2 U
  · simp [h,actualPaperNativeMoldAlg432]
  · simp [h]

end
end Paper
#print axioms Paper.actualPaperNativeOriginalNumbEAdd432
#print axioms Paper.actualPaperNativeOriginalExponentAdd432
#print axioms Paper.actualPaperNativeOriginalMaskedScalarExponent432
