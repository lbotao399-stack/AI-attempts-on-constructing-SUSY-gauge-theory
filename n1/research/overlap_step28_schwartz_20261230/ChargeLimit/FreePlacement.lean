import ChargeLimit.FreeHomogeneity

/-! The literal four-slot ordering is the one used in reflectedSquare.
Moving the translated variables into the kernel leaves the internal
pair differences fixed. -/
noncomputable section
open Paper MeasureTheory
namespace ChargeLimit.Free
open Tubes

def wick (p : Double) : ℂ :=
  four p (fun a d => line a d (p.1.1-p.2.2))
    (fun c b => line c b (p.2.1-p.1.2))

def lifted (t : ℝ) : Double := ((tick t,tick t),(0,0))

theorem wick_lift (p : Double) (t : ℝ) : wick (lifted t + p) = doubled t p := by
  have hl (x y : X) : tick t + x - y = x-y + tick t := by abel
  have hr (x y : X) : x - (tick t+y) = x-y - tick t := by abel
  simp only [wick,doubled,four,lifted,Prod.fst_add,Prod.snd_add,zero_add,
    hl,hr,sub_add_cancel]

def doubleTest (f g : Test) (t : ℝ) (p : Double) : ℂ :=
  let u := Ordered.fourSlots t f g
  (u 0 p.1.1 * u 1 p.1.2) * (u 2 p.2.1 * u 3 p.2.2)

theorem doubleTest_lift (g : Test) (p : Double) (t : ℝ) :
    doubleTest (reflect g) g t (lifted t + p) = weight g p.1 * weight g p.2 := by
  change (advance t (reflect g) (tick t+p.1.1) *
    advance t (reflect (reflect g)) (tick t+p.1.2)) *
    (reflect g (0+p.2.1) * g (0+p.2.2)) = _
  simp only [weight,advance_apply,reflect_twice,add_sub_cancel_left,zero_add]

theorem doubleMean_eq (g : Test) (t : ℝ) :
    doubleMean g t = ∫ p : Double, doubleTest (reflect g) g t p * wick p := by
  letI := double_haar
  rw [← integral_add_left_eq_self _ (lifted t)]
  simp only [doubleTest_lift,wick_lift,doubleMean]

end ChargeLimit.Free
