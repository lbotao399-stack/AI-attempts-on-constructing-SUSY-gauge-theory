import OriginalActualPhysicalRowPriceBinding851
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Literal original good selected carry branch. No derivative of the
raw min/clamp at a crossing threshold; exact analytic extension on
the selected numerical row. Uses already compiled original Input. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualSixPhysicalRows851
open Matrix Filter
open scoped BigOperators Matrix Topology
variable {n m : ℕ} [NeZero n] [NeZero m]
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]
local notation "Inp" => Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K)

/-- On exactly the prescribed good physical contributing carry,
both direct clamp and secondary retained selector are identity. -/
theorem actualCarry_good_eq (X : Inp) (c : CC C)
    (ht : 0<X.tc)
    (hr : chord (X.coarseGroup c.1) ≤ X.tc)
    (hm : X.eval.maskc c.1=true) :
    carry X.eval c=X.eval.coarse c := by
  have hcl : clamp X.tc (chord (X.coarseGroup c.1))=1 := by
    unfold clamp
    split
    · rfl
    · rename_i h0
      have hpos : 0<chord (X.coarseGroup c.1) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hratio : 1≤X.tc/chord (X.coarseGroup c.1) :=
        (le_div_iff₀ hpos).2 (by simpa using hr)
      exact min_eq_left hratio
  unfold carry coarseCarry
  change (if c.2.1=0 then
    clamp X.tc (chord (X.coarseGroup c.1))*X.eval.coarse c
    else if X.eval.maskc c.1 then X.eval.coarse c else 0)=_
  rw [hcl,hm]
  simp

/-- True finite physical contributing candidate set P (e.g. literal
firstCarryColumns). This is the original good-branch expression,
not a reselecting numerical row and not an independent carry. -/
def actualGoodPull (X : Inp) (a : InputRow F B) (P : Finset (CC C)) : ℝ :=
  ∑c∈P,X.M a c*X.eval.coarse c

theorem actualPull_good_eq (X : Inp) (a : InputRow F B) (P : Finset (CC C))
    (ht : 0<X.tc)
    (hzero : ∀c,c∉P→X.M a c=0)
    (hgood : ∀c∈P,chord (X.coarseGroup c.1)≤X.tc ∧ X.eval.maskc c.1=true) :
    pull X.eval a = actualGoodPull X a P := by
  classical
  unfold pull actualGoodPull Matrix.mulVec dotProduct
  change (∑c:CC C,X.M a c*carry X.eval c)=_
  calc
    _=∑c∈P,X.M a c*carry X.eval c:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ P)
      intro c _ hc
      rw [hzero c hc,zero_mul]
    _=_:=by
      apply Finset.sum_congr rfl
      intro c hc
      rw [actualCarry_good_eq X c ht (hgood c hc).1 (hgood c hc).2]

/-- Smooth good-side extension, even at an equality threshold.
The physical M and transported coarse rows are actual finite
path/curvature products on the same protected chart. -/
theorem actualGoodPull_curve_differentiableAt
    (X : ℝ→Inp) (s : ℝ) (a : InputRow F B) (P : Finset (CC C))
    (hM : ∀c∈P,DifferentiableAt ℝ (fun t=>(X t).M a c) s)
    (hC : ∀c∈P,DifferentiableAt ℝ (fun t=>(X t).eval.coarse c) s) :
    DifferentiableAt ℝ (fun t=>actualGoodPull (X t) a P) s := by
  unfold actualGoodPull
  exact DifferentiableAt.fun_sum (fun c hc=>(hM c hc).mul (hC c hc))

/-- On a true neighborhood staying in the selected good branch, this
is also the derivative of literal physical pull. An equality point
with no such neighborhood uses the extension above, not this claim. -/
theorem actualPull_good_curve_differentiableAt
    (X : ℝ→Inp) (s : ℝ) (a : InputRow F B) (P : Finset (CC C))
    (hM : ∀c∈P,DifferentiableAt ℝ (fun t=>(X t).M a c) s)
    (hC : ∀c∈P,DifferentiableAt ℝ (fun t=>(X t).eval.coarse c) s)
    (hbranch : ∀ᶠ t in 𝓝 s,0<(X t).tc ∧
      (∀c,c∉P→(X t).M a c=0) ∧
      (∀c∈P,chord ((X t).coarseGroup c.1)≤(X t).tc ∧
        (X t).eval.maskc c.1=true)) :
    DifferentiableAt ℝ (fun t=>pull (X t).eval a) s := by
  apply (actualGoodPull_curve_differentiableAt X s a P hM hC).congr_of_eventuallyEq
  exact hbranch.mono (fun t ht=>actualPull_good_eq (X t) a P ht.1 ht.2.1 ht.2.2)

end Step17Source.Occupied.HardTwo
