import SignedPressure.Finite

/-! The same delayed periods and the original cutoff thresholds as in PressureRatio.Display suffice. Both offsets disappear from the conclusion. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace SignedPressure

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio SelectedVacua PressureWindow Recon Recon.OnePt
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

theorem remove_padding {a b : ℕ} {A : ℝ}
    (good : ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N)
    (hc : 0 < C) (width : F.lo+4*C = F.hi)
    (g : Input (completed S d K C a b A) u) :
    SmallOn (window F C) (fun i N x => -diff S d i N x) := by
  intro ε p
  apply restore_offsets (a := a) (b := b)
  filter_upwards [lower_panel g ε p] with i h
  filter_upwards [h,anchor_eventual good K i] with N k r
  have same : coreWindow (completed S d K C a b A) = window F C := by
    change Icc (F.lo+C) (F.hi-C) = _
    rw [← width]
    rfl
  rw [same] at k
  obtain ⟨E,m,s,v,y⟩ := k
  refine ⟨E,m,s,v,fun x hx => ?_⟩
  have j := window_sub hc width.le (s hx)
  have z := y x hx
  simp only [Model.rat,completed,rows,lane,readRow,r,comp_apply,Nat.mul_one] at z
  have e : ratio ((F.tr F.lo).size ((a+i)*d) (b+N)) (S.b ((a+i)*d) (b+N) x).re =
      ZP F x ((a+i)*d) (b+N) / ZA F x ((a+i)*d) (b+N) := by
    change (S.model 1 1 1).rat ((a+i)*d) (b+N) x = _
    rw [model_rat S j,(ZA_eq F x _ _).2]
    rfl
  rw [diff,← e,← neg_div]
  exact z

theorem small_negative (lat : Lattices F j l) (hK : 0 < K)
    (hc : 0 < C) (width : F.lo+4*C ≤ F.hi)
    (size : PartitionSize S) (links : Narrow F l K C) (anch : Anchored S (l*K) C hc width)
    (w : Light (vol S (l*K)) u) (sign : AtScaleSign S (l*K) C u) :
    SmallOn (window F C) (fun i N x => -diff S (l*K) i N x) := by
  have sl : Lattices (strip F hc width) j l := ⟨lat.pos,lat.spacing,lat.side⟩
  obtain ⟨A,hA,price⟩ := anch
  obtain ⟨a,b,base,ok⟩ := grace (K := K) (C := C) price links
  have g := raw_frame sl hK hc le_rfl size hA base
  have reduced : AtScaleSign (restrictDisk hc width S) (l*K) C u := by
    intro B ε hε
    filter_upwards [sign B ε hε] with i hi
    intro x hx c h H r e z
    exact hi x hx c h H r e ⟨z.pos,z.vacuum,z.ratio,z.energy⟩
  have f : Input (completed (restrictDisk hc width S) (l*K) K C a b A) (fun i => u (a+i)) :=
    ⟨g,raw_point sl hA base,transmit_weight w,transmit_sign ok rfl reduced⟩
  exact remove_padding (S := restrictDisk hc width S) ok hc rfl f

end SignedPressure

#print axioms SignedPressure.remove_padding
#print axioms SignedPressure.small_negative
