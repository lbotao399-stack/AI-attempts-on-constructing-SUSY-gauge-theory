import Su2Construction.TimeSigns
import Su2Construction.MirrorRow

/-! Exact temporal representation on rows and on the periodic gauge links. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

open ActualMicroscopicRowsU01

theorem time_slot (s : ℤ) (i : Slot n) :
    (timeMove s).slot i = ((timeMove s).site i.1,i.2) := rfl

theorem time_add_site (s t : ℤ) (x : Site n) :
    (timeMove (s+t)).site x = (timeMove s).site ((timeMove t).site x) := by
  simp only [time_site,cls_add]
  congr 3
  abel

theorem time_add_slot (s t : ℤ) (i : Slot n) :
    (timeMove (s+t)).slot i = (timeMove s).slot ((timeMove t).slot i) := by
  simp only [time_slot,time_add_site]

theorem time_zero_slot (i : Slot n) : (timeMove 0).slot i = i := by
  simp [time_slot,time_site,cls_zero]

theorem time_period_slot (i : Slot n) : (timeMove (n:ℤ)).slot i = i := by
  simp [time_slot,time_site,cls_period]

theorem time_sgn_add (s t : ℤ) (x : Site n) : (timeMove (s+t)).sgn x =
    (timeMove t).sgn x * (timeMove s).sgn ((timeMove t).site x) := by
  rw [add_comm s t,time_sgn,turn_add,time_sgn,time_sgn,time_site]
  rfl

theorem time_row_add (s t : ℤ) (v : Test (Slot n)) :
    timeRow s (timeRow t v) = timeRow (s+t) v := by
  funext j
  obtain ⟨i,rfl⟩ := (timeMove (n:=n) (s+t)).slot.surjective j
  rw [timeRow,timeRow,timeRow,(timeMove (s+t)).row_at,time_add_slot,
    (timeMove s).row_at,(timeMove t).row_at,time_sgn_add,mul_assoc]
  rfl

theorem time_row_zero (v : Test (Slot n)) : timeRow 0 v = v := by
  funext i
  simpa only [timeRow,time_zero_slot,time_sgn,turn_zero,mul_one] using (timeMove 0).row_at v i

theorem time_row_period (v : Test (Slot n)) : timeRow (n:ℤ) v = -v := by
  funext i
  simpa only [timeRow,time_period_slot,time_sgn,turn_period,mul_neg_one,Pi.neg_apply]
    using (timeMove (n:ℤ)).row_at v i

theorem time_cfg_add (s t : ℤ) (U : Config n) :
    (timeMove t).cfg ((timeMove s).cfg U) = (timeMove (s+t)).cfg U := by
  funext l
  simp only [Move.cfg,time_add_site]

theorem time_cfg_zero (U : Config n) : (timeMove 0).cfg U = U := by
  funext l
  simp [Move.cfg,time_site,cls_zero]

theorem time_cfg_period (U : Config n) : (timeMove (n:ℤ)).cfg U = U := by
  funext l
  simp [Move.cfg,time_site,cls_period]

theorem mirror_time_site (s : ℤ) (x : Site n) :
    rsite 3 ((timeMove s).site x) = (timeMove (-s)).site (rsite 3 x) := by
  simp [rsite,time_site,cls_neg,neg_add,add_comm]

theorem mirror_time_slot (s : ℤ) (i : Slot n) :
    mirrorSlot ((timeMove s).slot i) = (timeMove (-s)).slot (mirrorSlot i) := by
  simp only [time_slot,mirrorSlot,mirror_time_site]

theorem mirror_time_sign (s : ℤ) (i : Slot n) :
    (timeMove s).sgn i.1 * mirrorSign ((timeMove s).slot i) =
      mirrorSign i * (timeMove (-s)).sgn (mirrorSlot i).1 := by
  have h := turn_mirror s i.1.2.2.2
  have hc (x : Site n) : coord x 3 = x.2.2.2 := rfl
  have hr (x : Site n) : (rsite 3 x).2.2.2 = -x.2.2.2 := rfl
  simp only [time_slot,mirrorSlot,mirrorSign,time_sgn,time_site,rsgn,hc,hr]
  linear_combination -(if i.2.1 = 0 ∨ i.2.1 = 3 then (-1:ℂ) else 1) * h

theorem mirror_time_row (s : ℤ) (v : Test (Slot n)) :
    mirrorRow n (timeRow s v) = timeRow (-s) (mirrorRow n v) := by
  funext j
  obtain ⟨z,rfl⟩ := (mirrorEquiv n).surjective j
  obtain ⟨i,rfl⟩ := (timeMove (n:=n) s).slot.surjective z
  change mirrorRow n (timeRow s v) (mirrorSlot ((timeMove s).slot i)) =
    timeRow (-s) (mirrorRow n v) (mirrorSlot ((timeMove s).slot i))
  rw [mirror_at,timeRow,(timeMove s).row_at,star_mul',Move.sgn_star,mirror_time_slot,
    timeRow,Move.row_at,mirror_at,mul_assoc,mirror_time_sign,mul_assoc]

theorem mirror_time_cfg (s : ℤ) (U : Config n) :
    (timeMove s).cfg (rcfg 3 U) = rcfg 3 ((timeMove (-s)).cfg U) := by
  funext l
  simp only [Move.cfg,rcfg,mirror_time_site,Move.back]

theorem reflected_links_read (U : Config n) (x : Site n) (d : Fin 4) :
    reflectedLinks U (x,d) =
      if d = 3 then (U (rsite 3 x,3))⁻¹ else U (advance (rsite 3 x) 3,d) := by
  have he (y : Site n) : (timeMove 1).site y = advance y 3 := by
    rw [time_site,cls_one]
    rfl
  simp only [reflectedLinks,rcfg,Move.cfg,he,advance_retreat]

end XuGap.Su2Construction
end
