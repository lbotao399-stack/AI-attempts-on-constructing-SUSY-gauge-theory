import XuGap.OriginalRNPhysicalDenseLorentz851
import XuGap.OriginalU06PhysicalColumnLinear851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology
open scoped BigOperators
variable {H ι J I L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace L] [FrechetUrysohnSpace L] [Group L]
 {S:JointSpectrum H} (P0:ActualOriginalPoincareFiber (L:=L) S) (g:I→L) (hg:DenseRange g)
 (hG:Continuous P0.G)
 (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (a:L→ι→ι)
 (hLabel:∀ i,∃ A:Finset J,∃ c:L→J→ℂ, (∀ j∈A,Continuous (fun l=>c l j))∧
    ∀ l f,(F.smear (a l i) f).act=∑ j∈A,c l j•(F.smear (b j) f).act)
 (hTest:∀ f:SpaceTest,Continuous (fun l:L=>actualShapePush (P0.P l) f))
include hg hG hM hLabel hTest in
/-- Common actual source sequence for arbitrary Lorentz motion from true finite-dimensional
physical label action and continuous Schwartz pushforward. No independently selected sequence. -/
theorem originalRNPhysicalLorentzSequence851 (l:L)(i:ι)(f:SpaceTest):
    ∃ e:ℕ→I,∃ q:ℝ,Tendsto (g ∘ e) atTop (𝓝 l) ∧ 0≤q ∧
     EnergyLipschitz (P0.G l) q ∧ (∀ n,EnergyLipschitz (P0.G (g (e n))) q) ∧
     ∀ k,Tendsto (fun n=>(originalU06RNFullRegister851 (M (a (g (e n)) i))
      (actualShapePush (P0.P (g (e n))) f)).cols k) atTop
     (𝓝 ((originalU06RNFullRegister851 (M (a l i)) (actualShapePush (P0.P l) f)).cols k)):=by
  obtain ⟨e,q,he,hq,hL,hLa⟩:=originalRNPhysicalDenseLorentz851 g hg P0.G hG l
  obtain ⟨A,c,hc,hEq⟩:=hLabel i
  refine ⟨e,q,he,hq,hL,hLa,?_⟩
  intro k
  exact originalU06PhysicalColumnLinearTendsto851 F M b hM (a l i) (fun n=>a (g (e n)) i)
    (actualShapePush (P0.P l) f) (fun n=>actualShapePush (P0.P (g (e n))) f) A (c l) (fun n=>c (g (e n)))
    ((hTest f).continuousAt.tendsto.comp he) (fun j hj=>(hc j hj).continuousAt.tendsto.comp he)
    (hEq l _) (fun n=>hEq (g (e n)) _) k
#print axioms originalRNPhysicalLorentzSequence851
end
end XuGap.NativeSchwartz
