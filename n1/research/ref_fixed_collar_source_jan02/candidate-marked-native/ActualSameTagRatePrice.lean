import YM.CF.Oath.Knight
import ActualSameTagOwnerPrice
import ActualSameTagRiskReceiver

/-! Same-tag owner tariff is bounded by half the old mixed *price*
on duplicated tolls. Neither duplicate is a new physical meter. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Filter Metric Finset Fock Pastry Scree Skye Cube Lat
open Hake Haro Urn Matrix SU RG Eire Stilo Yaw Push.AbsoluteSums.Trees
open scoped BigOperators Classical
variable {N P B:Side}{S:StepData (Domain N B) (Domain P B)}
variable {G:Ratio (mid N B) (mid P B)}
local notation "D" => Dwell (mid N B)
local notation "RK" => Track (Ride S) (Raid D)

def duplicateToll (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G)):
    TailB→Support (Domain P B)→Toll (Iota G):=fun a=>Qx (a.1,b)

def duplicateMeter {t:ℝ}(b:Bool)(W:Meter TailB G t):Meter TailB G t :=
  fun a=>W (a.1,b)

lemma duplicateSuite {t:ℝ}(b:Bool)(W:Meter TailB G t)
    (Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (h:∀ a X,Suite (badge _) (pinH G t true) (pinH G t false) X (Qx a X) (W a X)):
    ∀ a X,Suite (badge _) (pinH G t true) (pinH G t false) X
      (duplicateToll b Qx a X) (duplicateMeter b W a X) :=
  fun a X=>h (a.1,b) X

lemma sameTariff (P:BudgetPoint)(o:Seat (mid N B))(h:ℝ)(b:Bool)
    (i j:Single (mid N B))(hne:i≠j):
    tariff P o h (samePair b i j)=tariff P o h (Haro.tray i j) := by
  unfold tariff endL samePair Haro.tray
  have he:( {(b,i),(b,j)}:Finset D).card=2:=by simp [hne]
  rw [he]
  simp

lemma rateOwnerHalf (P:BudgetPoint)(o:Seat (mid N B))(h:ℝ)(hh:0≤h)
    (b:Bool)(A:Ride S)(c:ℝ)(hc:0≤c)(i j:Single (mid N B)):
    0≤ownerPairPrice b A c i j ∧
    rateT (tariff P o h) (ownerPairPrice b A c i j) ≤
      (1/2:ℝ) • rateT (tariff P o h) (Oath.mintX A c (Haro.tray i j)) := by
  by_cases he:i=j
  · unfold ownerPairPrice
    rw [if_pos he]
    refine ⟨le_rfl,?_⟩
    rw [show rateT (tariff P o h) (0:RK)=0 from by ext O; simp [rateT,joinV]]
    apply smul_nonneg (by norm_num)
    intro O
    rw [Oath.titleP]
    simp only [Pi.single_apply]
    split
    · exact mul_nonneg (by unfold tariff; positivity) hc
    · exact le_rfl
  · unfold ownerPairPrice
    rw [if_neg he]
    refine ⟨Oath.lance _ _ (by positivity),?_⟩
    rw [Oath.titleP,Oath.titleP,sameTariff P o h b i j he]
    intro O
    simp only [Pi.single_apply,Pi.smul_apply]
    split_ifs <;> ring_nf <;> exact le_rfl

lemma rateSameBill (P:BudgetPoint)(o:Seat (mid N B))(h:ℝ)(hh:0≤h)
    (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (r s:Rock (mid P B))(A:Ride S)(ky:ℕ)(c:ℝ)(hc:0≤c)
    (i j:Rock (mid N B))(X Y:Support (Domain P B))
    (hk:∀ a X,0≤Qx a X):
    0≤billSame b Qx r s A ky c i j X Y ∧
      rateT (tariff P o h) (billSame b Qx r s A ky c i j X Y) ≤
      (1/2:ℝ) • rateT (tariff P o h)
        (Oath.billQ (G:=G) (S:=S) ky (duplicateToll b Qx) r s A c i j X Y) := by
  let C:=paintL G r i (Qx (true,b) X)*paintL G s j (Qx (true,b) Y)*c
  have hC:0≤C:=by
    unfold C paintL
    exact mul_nonneg (mul_nonneg (sum_nonneg fun p _=>sum_nonneg fun q _=>hk _ _ _ _)
      (sum_nonneg fun p _=>sum_nonneg fun q _=>hk _ _ _ _)) hc
  have hp(p q:SU.Slot):=rateOwnerHalf P o h hh b
    (A⊔mark_l S ky X⊔mark_l S ky Y) C hC (i,p) (j,q)
  refine ⟨?_,?_⟩
  · exact sum_nonneg fun p _=>sum_nonneg fun q _=>(hp p q).1
  · intro O
    unfold billSame Oath.billQ duplicateToll rateT
    simp only [Finset.sum_apply,joinVsum,Pi.smul_apply]
    rw [Finset.smul_sum]
    apply sum_le_sum
    intro p _
    rw [Finset.smul_sum]
    apply sum_le_sum
    intro q _
    exact (hp p q).2 O

lemma rateSameMap (P:BudgetPoint)(o:Seat (mid N B))(h:ℝ)(hh:0≤h)
    (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (r s:Rock (mid P B))(A:Support (Domain N B))(ky:ℕ)(c:ℝ)(hc:0≤c)
    (J:Finset (Support (Domain P B)×Support (Domain P B)))
    (hk:∀ a X,0≤Qx a X):
    0≤mapSame (S:=S) b Qx r s (beamH A) ky c J ∧
      rateT (tariff P o h) (mapSame (S:=S) b Qx r s (beamH A) ky c J) ≤
      (1/2:ℝ) • rateT (tariff P o h)
        (Oath.mapK (G:=G) (S:=S) ky (duplicateToll b Qx) r s A c J) := by
  have hp(a:Support (Domain P B)×Support (Domain P B))(i j:Rock (mid N B)):=
    rateSameBill (S:=S) P o h hh b Qx r s (beamH A) ky c hc i j a.1 a.2 hk
  refine ⟨sum_nonneg fun a _=>sum_nonneg fun i _=>sum_nonneg fun j _=>(hp a i j).1,?_⟩
  intro O
  unfold rateT mapSame Oath.mapK
  simp only [Finset.sum_apply,joinVsum,Pi.smul_apply]
  repeat rw [Finset.smul_sum]
  apply sum_le_sum
  intro a _
  rw [Finset.smul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.smul_sum]
  apply sum_le_sum
  intro j _
  exact (hp a i j).2 O

lemma strung_below {a r:ℝ}{A:Support (Domain N B)}{B0:ℕ}
    {F W:Track (Ride S) ℝ}(hf:0≤F)(h: F≤W)(hw:Strung A W B0 a r):
    Strung A F B0 a r := by
  refine ⟨hf,fun O hO=>hw.spear O (fun hz=>hO (le_antisymm (hz ▸ h O) (hf O))),?_⟩
  apply le_trans _ hw.pay
  unfold stampQ
  exact sum_le_sum fun O _=>mul_le_mul_of_nonneg_left (h O) (Real.exp_pos _).le

-- This directly consumes the existing native mixed rent result after
-- price-only duplication. No physical density is altered.
lemma strungSameMap (P:BudgetPoint)(o:Seat (mid N B))(h:ℝ)(hh:0≤h)
    (b:Bool)(Qx:TailB→Support (Domain P B)→Toll (Iota G))
    (r s:Rock (mid P B))(A:Support (Domain N B))(ky:ℕ)(c:ℝ)(hc:0≤c)
    (J:Finset (Support (Domain P B)×Support (Domain P B)))
    (hk:∀ a X,0≤Qx a X){B0:ℕ}{a γ:ℝ}
    (hm:Strung A (rateT (tariff P o h)
      (Oath.mapK (S:=S) ky (duplicateToll b Qx) r s A c J)) B0 a γ):
    Strung A (rateT (tariff P o h) (mapSame (S:=S) b Qx r s (beamH A) ky c J)) B0 a (γ/2) := by
  obtain ⟨hn,hp⟩:=rateSameMap (S:=S) P o h hh b Qx r s A ky c hc J hk
  have hnon:0≤rateT (tariff P o h) (mapSame (S:=S) b Qx r s (beamH A) ky c J) := by
    intro O
    unfold rateT joinV
    exact sum_nonneg fun K _=>mul_nonneg (by unfold tariff; positivity) (hn O K)
  have h':=hm.linear (show 0≤(1/2:ℝ) by norm_num)
  apply strung_below hnon hp
  convert h' using 1
  ring
end YM.CF.Oath.SameTag
