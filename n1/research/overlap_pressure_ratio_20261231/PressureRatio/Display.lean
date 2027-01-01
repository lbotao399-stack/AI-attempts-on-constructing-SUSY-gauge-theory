import PressureRatio.Pair
import VacuumShare.Detect

/-! The comparison and sign use the weight at the actual retained period, including its initial offset. Covering the missing cutoffs does not change either limit. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

variable {u : ℕ → ℝ} {a b : ℕ} {A : ℝ}

theorem part_raw (S : Disk F) {t : ℝ} (p : 0 < t) {x : ℝ} (hx : x ∈ F.I) (i N : ℕ) :
    1 - VacuumShare.damp (t * ratio ((F.tr F.lo).size i N) (S.b i N x).re) =
      part F t i N x := by
  have r : ratio ((F.tr F.lo).size i N) (S.b i N x).re = ZP F x i N / ZA F x i N := by
    change (S.model 1 1 1).rat i N x = _
    rw [model_rat S hx,(ZA_eq F x i N).2]
    rfl
  rw [r,← mul_div_assoc,(scalar_ratio (ZA_eq F x i N).1 (mul_pos p (magnetic_pos _ _ _ _)).le).2]
  rfl

theorem display (good : ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N)
    (hc : 0 < C) (width : F.lo+4*C = F.hi) (v : Comparison S d C u) :
    detected (panel (completed S d K C a b A) (fun i => u (a+i))) := by
  obtain ⟨w,η,p,t⟩ := v
  have up (n : ℕ) : Tendsto (fun i => n+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i n) tendsto_id
  refine ⟨η,p,?_⟩
  filter_upwards [(up a).eventually t] with i hi
  filter_upwards [(up b).eventually hi,anchor_eventual good K i] with N hn hN
  refine hn.trans_eq ?_
  change (∫ x in window F C, part F (u (a+i)) ((a+i)*d) (b+N) x) = ∫ x in Icc (F.lo+C) (F.hi-C), _
  rw [← width]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have v0 := window_sub hc width.le hx
  simp only [Model.rat,panel,sharePair,tilt,completed,rows,lane,readRow,hN,comp_apply,Nat.mul_one]
  exact (part_raw S (w.pos (a+i)) v0 _ _).symm


theorem transmit_sign {a b : ℕ} {A : ℝ}
    (good : ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N)
    (width : F.lo+4*C = F.hi) (sign : AtScaleSign S d C u) :
    SignTest (completed S d K C a b A) (fun i => u (a+i)) := by
  have t : Tendsto (fun i => a+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i a) tendsto_id
  intro B ε hε
  filter_upwards [t.eventually (sign B ε hε)] with i hi
  intro x hx c hc H r e z
  change x ∈ Ioo F.lo F.hi at hx
  exact hi x (by rwa [width]) _ (fun _ _ k => Nat.add_lt_add_left (hc k) b) H r e (late_at good hc hx z)


theorem transmit_weight (h : Light (vol S d) u) :
    Light (completed S d K C a b A).V (fun i => u (a+i)) := by
  refine ⟨fun _ => h.pos _,fun _ => h.small _,?_⟩
  have t : Tendsto (fun i => a+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i a) tendsto_id
  change Tendsto (fun i => -Real.log (u (a+i)) / S.L ((a+i*1)*d)^4) atTop (𝓝 0)
  simpa only [comp_def,vol,Nat.mul_one] using h.fade.comp t

end PressureRatio

#print axioms PressureRatio.part_raw
#print axioms PressureRatio.display
#print axioms PressureRatio.transmit_sign
#print axioms PressureRatio.transmit_weight
