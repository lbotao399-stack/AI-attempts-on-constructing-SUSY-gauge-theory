import ActualSelectedGoodCarryCurve432
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The original finite carry pull in arbitrary multivariate held
coordinates, using its good-side extension at a threshold. No raw
min derivative is asserted across a changing branch. Smoothness of
the actual M and coarse entries on the same chart are premises;
quantitative weighted mixed-jet prices remain distinct. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
open Matrix Filter
open scoped BigOperators Matrix Topology
noncomputable section
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]
local notation "Inp" => Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualPaperGoodPull_multivariate_contDiffAt432
    (X : E→Inp) (s:E) (a:InputRow F B) (P:Finset (CC C))
    (k:WithTop ℕ∞)
    (hM:∀c∈P,ContDiffAt ℝ k (fun t=>(X t).M a c) s)
    (hC:∀c∈P,ContDiffAt ℝ k (fun t=>(X t).eval.coarse c) s):
    ContDiffAt ℝ k (fun t=>actualGoodPull (X t) a P) s:=by
  unfold actualGoodPull
  exact ContDiffAt.sum (fun c hc=>(hM c hc).mul (hC c hc))

/-- The literal physical read also has this multivariate smoothness only
when the full original selected good branch stays fixed near the point. -/
theorem actualPaperPull_good_multivariate_contDiffAt432
    (X:E→Inp)(s:E)(a:InputRow F B)(P:Finset (CC C))(k:WithTop ℕ∞)
    (hM:∀c∈P,ContDiffAt ℝ k (fun t=>(X t).M a c) s)
    (hC:∀c∈P,ContDiffAt ℝ k (fun t=>(X t).eval.coarse c) s)
    (hbranch:∀ᶠ t in 𝓝 s,0<(X t).tc ∧
      (∀c,c∉P→(X t).M a c=0) ∧
      (∀c∈P,chord ((X t).coarseGroup c.1)≤(X t).tc ∧
        (X t).eval.maskc c.1=true)):
    ContDiffAt ℝ k (fun t=>pull (X t).eval a) s:=by
  apply (actualPaperGoodPull_multivariate_contDiffAt432 X s a P k hM hC).congr_of_eventuallyEq
  exact hbranch.mono (fun t ht=>actualPull_good_eq (X t) a P ht.1 ht.2.1 ht.2.2)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPaperGoodPull_multivariate_contDiffAt432
#print axioms Step17Source.Occupied.HardTwo.actualPaperPull_good_multivariate_contDiffAt432
