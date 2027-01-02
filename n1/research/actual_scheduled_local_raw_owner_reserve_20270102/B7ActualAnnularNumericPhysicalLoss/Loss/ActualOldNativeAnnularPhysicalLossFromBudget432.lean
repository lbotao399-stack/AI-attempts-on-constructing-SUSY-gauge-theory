import ActualOldNativeAnnularOriginalLogBudget432
import OriginalActualWeightedAnnularNative851
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOwnerEnergyBinding851 XuGap.ActualWeightedAnnularNative851
noncomputable section
set_option maxHeartbeats 500000
variable {Y F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype H]
  [DecidableEq F][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]

/-- The literal original annular loss, with actual rawOwned roster
counts. In the original stage the three cardinal bounds are supplied
by actualOldNativeOwnerSignedOuterCardPrice432, and tc/cdc are rfl on
the actual same registered held Xh. Only the scalar fields of X
enter this loss; no independent matrix fit or extra unmarked gate. -/
theorem actualOldNativeAnnularPhysicalLossFromBudget432
    (X:H→Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (outer:Y→Bool)(fine:H→F→Y)(noise:H→B→Y)(coarse:H→C→Y)
    (Ccard r t tc cdc c0 A E V Dm Dg ns:ℝ)(hns:0≤ns)
    (hcdc:∀h,(X h).cdc=cdc)(htc:∀h,(X h).tc=tc)
    (hF:∀h,((rawOwned outer (fine h)).card:ℝ)≤Ccard*(1+r)^4*ns)
    (hB:∀h,((rawOwned outer (noise h)).card:ℝ)≤Ccard*(1+r)^4*ns)
    (hC:∀h,((rawOwned outer (coarse h)).card:ℝ)≤Ccard*(1+r)^4*ns)
    (hBudget:actualOldNativeAnnularOwnerCountBudget432 Ccard r t tc A E V Dm Dg cdc c0):
    ∀h,annularPhysicalLoss X outer fine noise coarse A E V Dm Dg h≤c0*t^2*ns/4:=by
  intro h
  rw [annularPhysicalLoss,hcdc h,htc h]
  exact hBudget _ _ _ ns (by positivity) (by positivity) (by positivity) hns (hF h) (hB h) (hC h)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularPhysicalLossFromBudget432
