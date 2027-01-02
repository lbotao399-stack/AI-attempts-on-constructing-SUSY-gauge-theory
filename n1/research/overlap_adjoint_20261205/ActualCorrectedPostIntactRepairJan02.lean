import ActualOldRHSRepairReferenceBorel432
import OriginalActualRepairReferenceGenerated851
import ActualOldNativeCopyWeakFromCoarseBall432
import ActualFrameExpScalarAndChord432
import ActualCorrectedProtectedPostAnalyticJan02

/-! Actual repair-cell passing on one literal physical selected
field. A proof-only weak gauge cancels the original sampled site
frame; the actual repair schedule/record is unchanged. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualCorrectedRHSOwnerPassRawJan02
    (U:Config n)(gf g:Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
    (rec:ActualOldRHSRepairInstruction432 (n:=n))(e:Link n)
    (h:∀l∈(actualExtendedRepairCellComplex432 rec.cells).closure
      ((actualExtendedRepairCellComplex432 rec.cells).owns e),
      chord (gaugeFrame g U l)≤a):
    actualOldRHSRepairRecordValue432 U gf a R rec e=U e:=by
  let C:=actualExtendedRepairCellComplex432 rec.cells
  let gg:Site n→SU2:=fun x=>g x*(gf x)⁻¹
  have hpass:passes C (gaugeFrame gf U) (C.owns e) a:=by
    refine ⟨gg,?_⟩
    intro l hl
    have he:gaugeFrame gg (gaugeFrame gf U) l=gaugeFrame g U l:=by
      unfold gg gaugeFrame
      group
    change chord (gaugeFrame gg (gaugeFrame gf U) l)≤a
    rw [he]
    exact h l hl
  have hp:=generatedReferencePassingRaw C (gaugeFrame gf U) a
    (actualExtendedRepairTolerance432 R) (actualExtendedRepairRank432 rec.rank)
    (actualExtendedRepairNet432 rec.net) 5 (C.owns e) hpass e (C.ownedMem e)
  unfold actualOldRHSRepairRecordValue432 actualPhysicalRepairGeneratedReference432
  change (gf e.1)⁻¹ * _ * ((gf (advance e.1 e.2))⁻¹)⁻¹=U e
  rw [hp]
  unfold gaugeFrame
  group

variable {N M:ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

/-- Local weak fine gauge from the actual held relative link
and literal centered replica, on the genuine input nofrozen chart.
No stationary-minimizer or raw-vacuum assumption is used. -/
theorem actualCorrectedPostFineGaugeChordJan02
    (L:ℕ)(hNM:N.val=L*M.val)(V:Config M.val)(g:Site M.val→SU2)
    (U:Config N.val)(E:SU2)(e:Link N.val)(s t:ℝ)
    (hU:U e=E*centeredReplica L V e)(hE:chord E≤s)
    (hC:chord (centeredReplica (n:=N.val) L (gaugeFrame g V) e)≤t):
    chord (gaugeFrame (fun x=>g (physicalParent L x)) U e)≤s+t:=by
  let p:=g (physicalParent L e.1)
  let q:=g (physicalParent L (advance e.1 e.2))
  have hcopy:p*centeredReplica (n:=N.val) L V e*q⁻¹=
      centeredReplica (n:=N.val) L (gaugeFrame g V) e:=
    actualOldNativeCopyCommonFrame432 L hNM V g e
  have he:gaugeFrame (fun x=>g (physicalParent L x)) U e=
      (p*E*p⁻¹)*centeredReplica (n:=N.val) L (gaugeFrame g V) e:=by
    rw [show gaugeFrame (fun x=>g (physicalParent L x)) U e=p*U e*q⁻¹ from rfl,hU,←hcopy]
    group
  rw [he]
  have hconj:chord (p*E*p⁻¹)=chord E:=by
    exact chordConj p E
  exact (nativeChordMul _ _).trans (by rw [hconj];linarith)

/-- Fresh profile is the original small smooth function of the
SQUARED norm ratio. Its support is ratio <2, not <4. -/
def actualCorrectedPostChiOutJan02(χ:ℝ→ℝ)(u:ℝ):ℝ:=χ (u^2)
theorem actualCorrectedPostChiOut_zeroJan02(χ:ℝ→ℝ)
    (hχ:∀x:ℝ,4≤x→χ x=0)(u:ℝ)(hu:2≤u):
    actualCorrectedPostChiOutJan02 χ u=0:=by
  apply hχ
  nlinarith [sq_nonneg (u-2)]

end
end Step17Source.Occupied.Marked
