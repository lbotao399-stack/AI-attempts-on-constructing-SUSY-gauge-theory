import XuGap.ActualGlobalPointWindowSource
import XuGap.ActualNativeColumnSummable
import Mathlib.Analysis.PSeries
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
  (e:ℕ→ℝ) (he:∀ n,0<e n) (a:ℕ→ℂ) (i:ι)
  (d:ℕ) {C:ℝ} (hC:0≤C)
  (h:∀ n j k:ℕ,‖a n • physicalPoint (X.fields.form i) (e n*(2+(j:ℝ)+k)) 0‖≤C*(1+(j:ℝ)+k)^d)
include he hC h in
theorem actualGlobalPointWindow_column:
    ∃ P:SpaceTest→ℝ,Continuous P ∧ P 0=0 ∧ (∀ f,0≤P f) ∧
      ∀ f l n,‖(actualGlobalPointBlocks X e he a i f d hC h).data l 2 n‖≤P f:=by
  obtain ⟨P,hP,hP0,hPnonneg,hW⟩:=actualGlobalPointWindow_cost S e he X a i d hC h
  let b (j:ℕ):ℝ:=1/(1+(j:ℝ))^2
  have hb:∀ j,0≤b j:=fun j=>by dsimp [b];positivity
  have hs:Summable b:=by
    simpa [b,Nat.cast_add,add_comm] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))
  let P' (f:SpaceTest):ℝ:=P f*(∑' j,b j)
  refine ⟨P',hP.mul continuous_const,by simp [P',hP0],
    fun f=>mul_nonneg (hPnonneg f) (tsum_nonneg hb),?_⟩
  intro f
  exact actualNativeColumn_of_summableWindows S e
    (actualGlobalPointBlocks X e he a i f d hC h) b hb hs (P f) (hPnonneg f) (hW f)
#print axioms XuGap.ActualUltraPreHilbert.actualGlobalPointWindow_column
end ActualUltraPreHilbert
end XuGap
