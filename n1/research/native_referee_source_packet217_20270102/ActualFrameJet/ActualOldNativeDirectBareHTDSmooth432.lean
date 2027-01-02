import ActualOldNativeDirectSignedWordExpSmooth432
import ActualOldNativeBareCappedBlockQuarter432
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c => v (e,c)))
def actualOldNativeDirectOpEntrySmooth432(A:E→Op n):Prop:=
  ∀i j,ContDiff ℝ 2 (fun v=>A v i j)
theorem actualOldNativeDirectOpEntrySmoothConst432(A:Op n):
    actualOldNativeDirectOpEntrySmooth432 (fun _=>A) :=
  fun _ _=>contDiff_const
theorem actualOldNativeDirectOpEntrySmoothMul432(A B:E→Op n)
    (hA:actualOldNativeDirectOpEntrySmooth432 A)(hB:actualOldNativeDirectOpEntrySmooth432 B):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>A v*B v):=by
  intro i j
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro k _
  exact (hA i k).mul (hB k j)
theorem actualOldNativeDirectOpEntrySmoothPow432(A:E→Op n)
    (hA:actualOldNativeDirectOpEntrySmooth432 A)(k:ℕ):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>(A v)^k):=by
  induction k with
  | zero=>simpa only [pow_zero] using actualOldNativeDirectOpEntrySmoothConst432 (1:Op n)
  | succ k ih=>
    have hh:=actualOldNativeDirectOpEntrySmoothMul432 (n:=n) (fun v=>(A v)^k) A ih hA
    simpa only [pow_succ] using hh
theorem actualOldNativeDirectOpEntrySmoothAdd432(A B:E→Op n)
    (hA:actualOldNativeDirectOpEntrySmooth432 A)(hB:actualOldNativeDirectOpEntrySmooth432 B):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>A v+B v):=fun i j=>(hA i j).add (hB i j)
theorem actualOldNativeDirectOpEntrySmoothSub432(A B:E→Op n)
    (hA:actualOldNativeDirectOpEntrySmooth432 A)(hB:actualOldNativeDirectOpEntrySmooth432 B):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>A v-B v):=fun i j=>(hA i j).sub (hB i j)
theorem actualOldNativeDirectOpEntrySmoothSMul432(A:E→Op n)(s:ℂ)
    (hA:actualOldNativeDirectOpEntrySmooth432 A):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>s • A v):=fun i j=>contDiff_const.mul (hA i j)
theorem actualOldNativeDirectOpEntrySmoothStar432(A:E→Op n)
    (hA:actualOldNativeDirectOpEntrySmooth432 A):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>star (A v)):=by
  intro i j
  simp only [Matrix.star_apply]
  exact Complex.conjCLE.contDiff.comp (hA j i)
theorem actualOldNativeDirectBareShiftSmooth432(cut:NativeSite n)(μ:Fin 4):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>actualOldNativeBareCutShift432 cut (Uexp v) μ):=by
  intro i j
  unfold actualOldNativeBareCutShift432
  by_cases h:j.1=advance i.1 μ ∧ i.2.1=j.2.1
  · simp only [if_pos h]
    apply ContDiff.mul contDiff_const
    simpa only [actualOldNativeAdjointBlock432,signedTransport,stepUnit,mul_one] using
      ((actualOldNativeDirectAdjointWordExpSmooth432 (n:=n) i.1 [Sum.inl μ] i.2.2 j.2.2).of_le (by simp) :
        ContDiff ℝ 2 (fun v:E=>actualOldNativeAdjointBlock432 (signedTransport (Uexp v) i.1 [Sum.inl μ]) i.2.2 j.2.2))
  · simp only [if_neg h];exact contDiff_const
theorem actualOldNativeDirectBareHSmooth432(cut:NativeSite n):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>actualOldNativeBareCutH432 cut (Uexp v)):=by
  unfold actualOldNativeBareCutH432
  apply actualOldNativeDirectOpEntrySmoothMul432
  · exact actualOldNativeDirectOpEntrySmoothConst432 _
  apply actualOldNativeDirectOpEntrySmoothAdd432
  · exact actualOldNativeDirectOpEntrySmoothConst432 _
  intro i j
  simp only [Matrix.sum_apply]
  apply ContDiff.sum
  intro μ _
  have hS:=actualOldNativeDirectBareShiftSmooth432 cut μ
  have hStar:=actualOldNativeDirectOpEntrySmoothStar432 _ hS
  apply actualOldNativeDirectOpEntrySmoothAdd432 _ _ _ _ i j
  · apply actualOldNativeDirectOpEntrySmoothSub432
    · exact actualOldNativeDirectOpEntrySmoothConst432 _
    apply actualOldNativeDirectOpEntrySmoothSMul432
    exact actualOldNativeDirectOpEntrySmoothAdd432 _ _ hS hStar
  · apply actualOldNativeDirectOpEntrySmoothMul432
    · exact actualOldNativeDirectOpEntrySmoothConst432 _
    apply actualOldNativeDirectOpEntrySmoothSMul432
    exact actualOldNativeDirectOpEntrySmoothSub432 _ _ hS hStar
theorem actualOldNativeDirectBareTSmooth432(cut:NativeSite n):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>actualOldNativeBareCutSlack432 cut (Uexp v)):=by
  unfold actualOldNativeBareCutSlack432 slack
  apply actualOldNativeDirectOpEntrySmoothSub432
  · exact actualOldNativeDirectOpEntrySmoothConst432 _
  apply actualOldNativeDirectOpEntrySmoothSMul432
  exact actualOldNativeDirectOpEntrySmoothPow432 _ (actualOldNativeDirectBareHSmooth432 cut) _
theorem actualOldNativeDirectBareHSSmooth432(A:E→Op n)
    (hA:actualOldNativeDirectOpEntrySmooth432 A)(x y:Site n):
    ContDiff ℝ 2 (fun v=>actualOldNativeBareSiteBlockHSsq432 (A v) x y):=by
  unfold actualOldNativeBareSiteBlockHSsq432
  apply ContDiff.sum
  intro a _
  apply ContDiff.sum
  intro b _
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hr:=Complex.reCLM.contDiff.comp (hA (x,a.1,a.2) (y,b.1,b.2))
  have hi:=Complex.imCLM.contDiff.comp (hA (x,a.1,a.2) (y,b.1,b.2))
  exact (hr.mul hr).add (hi.mul hi)
theorem actualOldNativeDirectBareCappedSmooth432(A:E→Op n)
    (hA:actualOldNativeDirectOpEntrySmooth432 A)(k:ℕ):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>actualOldNativeBareCappedBlocks432 k (A v)):=by
  intro i j
  unfold actualOldNativeBareCappedBlocks432 actualOldNativeBareBlockProfile432
  apply ContDiff.mul _ (hA i j)
  apply Complex.ofRealCLM.contDiff.comp
  have h := actualOldNativeDirectBareHSSmooth432 A hA i.1 j.1
  have hh:ContDiff ℝ 2 (fun v:E=>(4-actualOldNativeBareSiteBlockHSsq432 (A v) i.1 j.1/
    actualOldNativeBareBlockScale432 k)/3):=(contDiff_const.sub (h.div_const _)).div_const _
  exact Real.smoothTransition.contDiff.comp hh
theorem actualOldNativeDirectBareDSmooth432(cut:NativeSite n)(k:ℕ):
    actualOldNativeDirectOpEntrySmooth432 (fun v=>actualOldNativeBareCutCappedPower432 cut (Uexp v) k):=by
  unfold actualOldNativeBareCutCappedPower432
  exact actualOldNativeDirectBareCappedSmooth432 _ (actualOldNativeDirectOpEntrySmoothPow432 _
    (actualOldNativeDirectBareTSmooth432 cut) _) _
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectBareHSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectBareTSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectBareDSmooth432
