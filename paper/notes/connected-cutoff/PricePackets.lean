import PriceSigned
import PriceAttach
import YM.Extra.WILSON_STARTUP.Funds

/-! # The actual untruncated gauge activity with its compulsory packets -/
set_option maxHeartbeats 850000
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start YM.WilsonStartup.Padded
open scoped Classical ContDiff
noncomputable section
variable {G : Gauge} {n : Side} {D : Clip} {a : BudgetPoint} {f r : ℝ → ℝ}

def pricePackets (G : Gauge) (n : Side) (f r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ) :
    Activities G n :=
  { priceSheet G n f (b*(1-D.direct)) with
    K := fun i U => (raw G n D a b).K i U * priceAttach r (inventory n i) U }

theorem pricePackets_forced (G : Gauge) (n : Side) (f : ℝ → ℝ)
    (hr : Continuous r) (hD : Decent D a) (b : ℝ) :
    (pricePackets G n f r D a b).ForcedFamily a := by
  have h := forcedFamily (G:=G) (n:=n) hD b
  refine ⟨fun i k U => congrArg₂ (· * ·) (h.sym i k U) (priceAttach_gauge r _ U k),
    h.symtest,fun i => (h.meas i).mul (priceAttach_measurable hr _),h.meas_test,
    fun i U V he hf => ?_,h.reads_test,fun i U hi => h.permit i U (left_ne_zero_of_mul hi)⟩
  change (raw G n D a b).K i U * _ = (raw G n D a b).K i V * _
  rw [h.reads i U V he hf]
  by_cases hv : (raw G n D a b).K i V = 0
  · rw [hv,zero_mul,zero_mul]
  have hm : extent n i = region a (inventory n i) := (admitted_actual hv).2.2
  change Agrees (extent n i) U V at he
  rw [hm] at he
  exact congrArg (_ * ·) (priceAttach_local r hD.radius (inventory n i) U V he)

theorem pricePackets_moves (G : Gauge) (f r : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ) (s : Signed) (x : Site n) :
    Nonempty ((pricePackets G n f r D a b).Moves s x) := by
  refine ⟨{ ep := sends (sheetAction s x), kp := sends (footAction s x),
            reg_site := fun i => ?_, reg_support := fun i => ?_, forced_support := fun i => ?_,
            forced_inventory := fun i => ?_, forced_tests := fun _ _ => Iff.rfl,
            valuesE := fun i U => ?_, valuesK := fun i U => ?_ }⟩
  · change (eInfo _).site = affine s x (eInfo _).site
    rw [name_sends,eInfo_transport]
  · change (eInfo _).support = Finset.image _ (eInfo _).support
    rw [name_sends,eInfo_transport]
  · change (name (Foot n) _).val.1 = (name (Foot n) i).val.1.image _
    rw [name_sends,foot_trans]
  · change (name (Foot n) _).val.2 = (name (Foot n) i).val.2.image _
    rw [name_sends,foot_trans]
  · simp only [pricePackets,priceSheet,name_sends,fixed_sends]
    split
    · exact priceEntry_oriented ..
    rfl
  simp only [pricePackets,raw,Ovens.Pipes.pours,payload,inventory,name_sends,fixed_sends,
    foot_trans,priceAttach_oriented]
  split
  · rw [paid_oriented]
  rfl

end
end Paper.Occupied
