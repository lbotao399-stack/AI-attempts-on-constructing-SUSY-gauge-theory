import OriginalActualNativeReserveFromCarry851
import OriginalActualLocalOwnerRawSeed851
import Mathlib.Tactic

/-! Actual first source-adapter candidate: use two physical first
count theorem conclusions and the original local scalar delay.
No final owner energy/count-loss assumed. Source only. -/
namespace XuGap.ActualFirstUnaffectedPrimitiveDelay432
open scoped BigOperators Matrix
open ActualPhysicalRowPriceBinding851 ActualLocalOwnerRawSeed851
 ActualNativeReserveFromCarry851
noncomputable section

theorem firstUnaffectedPrimitiveDelay
    {F B C K Flag : Type}
    [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    [DecidableEq F] [DecidableEq B] [DecidableEq C] [DecidableEq Flag]
    {n m : ℕ} [NeZero n] [NeZero m]
    (X : Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (Af : Finset F) (Ab : Finset B) (Ac Aff : Finset C) (G : Finset Flag)
    (Rinner nInner : ℕ) (δf W Lcap E Bdef c : ℝ)
    -- ActualFirstSignedInnerCoarseCount432, same first X/live owner.
    (hCoarse : Ac.card ≤ 24*(2*Rinner+1)^4*nInner)
    -- ActualFirstInnerLivePrCountExact432, same chosen ancestor.
    (hLive : nInner ≤ actualN X Af Ab G δf W)
    (hcdc : 0 ≤ X.cdc) (ht : 0 ≤ X.t) (hE : 0 ≤ E) (hDef : 0 ≤ Bdef)
    (hDelay :
      24*(2*(Rinner:ℝ)+1)^4*
        (X.cdc*X.tc^4/8+
          6*(2*carryCap X Lcap*X.t)*E+
          3*(2*carryCap X Lcap*X.t)^2*Bdef) ≤ c/4*X.t^2) :
    let V:=2*carryCap X Lcap*X.t
    (X.cdc*X.tc^4/8+6*V*E+3*V^2*Bdef)*((Ac\Aff).card:ℝ)
      ≤ c/4*X.t^2*(actualN X Af Ab G δf W:ℝ) := by
  dsimp
  have hV : 0 ≤ 2*carryCap X Lcap*X.t := by
    have hh := carryCapNonneg X Lcap
    positivity
  have hCountNat : (Ac\Aff).card ≤
      24*(2*Rinner+1)^4*(actualN X Af Ab G δf W) :=
    (Finset.card_le_card Finset.sdiff_subset).trans
      (hCoarse.trans (Nat.mul_le_mul_left _ hLive))
  have hCount : ((Ac\Aff).card:ℝ) ≤
      24*(2*(Rinner:ℝ)+1)^4*(actualN X Af Ab G δf W:ℝ) := by
    exact_mod_cast hCountNat
  have hLoss : 0 ≤ X.cdc*X.tc^4/8+
      6*(2*carryCap X Lcap*X.t)*E+
      3*(2*carryCap X Lcap*X.t)^2*Bdef := by positivity
  calc
    _ ≤ (X.cdc*X.tc^4/8+
        6*(2*carryCap X Lcap*X.t)*E+
        3*(2*carryCap X Lcap*X.t)^2*Bdef)*
        (24*(2*(Rinner:ℝ)+1)^4*(actualN X Af Ab G δf W:ℝ)) :=
          mul_le_mul_of_nonneg_left hCount hLoss
    _ = (24*(2*(Rinner:ℝ)+1)^4*
        (X.cdc*X.tc^4/8+
          6*(2*carryCap X Lcap*X.t)*E+
          3*(2*carryCap X Lcap*X.t)^2*Bdef))*
          (actualN X Af Ab G δf W:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDelay (by positivity)
end
end XuGap.ActualFirstUnaffectedPrimitiveDelay432
