import ActualFirstCompactOrderedPairLogTangent432
import Step05ActualNativePhysicalInputAndPeriodCore432

/-! Actual hard MID physical two consecutive stored positive link
reads in the same raw chart. The supplied root map is instantiated
by the original doubled Paper.fineSite/sourceConfig bridge; this
module retains the exact physical advance and both original reads.
The whole log-input germ, not just its individual entries, has the
sum of the two ordered hard tangents. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
open Step17Source.Occupied.Marked
open scoped BigOperators Matrix ContDiff Topology
open Filter
noncomputable section
set_option quotPrecheck false
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "A"=>ActualFrameInput (N*2).val
local notation "B"=>ActualFrameInput N.val

def actualFirstCompactNativeMIDField432(r:Site N.val→Site (N*2).val)(a:A)(t:ℝ):Config N.val:=
  fun e=>actualFirstCompactOrderedPair432 (fun c=>a ((r e.1,e.2),c))
    (fun c=>a ((advance (r e.1) e.2,e.2),c)) t

def actualFirstCompactNativeMIDLogInput432(r:Site N.val→Site (N*2).val)(a:A)(t:ℝ):B:=
  fun q=>actualOldCompactLogVector432 (actualFirstCompactNativeMIDField432 N r a t q.1) q.2

def actualFirstCompactNativeMIDScalarTangent432(r:Site N.val→Site (N*2).val)(a:A):B:=
  fun q=>a ((r q.1.1,q.1.2),q.2)+a ((advance (r q.1.1) q.1.2,q.1.2),q.2)

theorem actualFirstCompactNativeMIDLogInputTangent432(r:Site N.val→Site (N*2).val)(a:A):
    HasDerivAt (actualFirstCompactNativeMIDLogInput432 N r a) (actualFirstCompactNativeMIDScalarTangent432 N r a) 0:=by
  apply hasDerivAt_pi.mpr
  intro q
  exact hasDerivAt_pi.mp (actualFirstCompactOrderedPairLogTangent432
    (fun c=>a ((r q.1.1,q.1.2),c)) (fun c=>a ((advance (r q.1.1) q.1.2,q.1.2),c))) q.2

theorem actualFirstCompactNativeMIDLogInputZero432(r:Site N.val→Site (N*2).val)(a:A):
    actualFirstCompactNativeMIDLogInput432 N r a 0=0:=by
  funext q
  simp only [actualFirstCompactNativeMIDLogInput432,actualFirstCompactNativeMIDField432,
    actualFirstCompactOrderedPair432,zero_smul,actualOldFrameExpZero432,mul_one]
  have h:actualOldCompactLogVector432 1=0:=by
    ext c
    simp [actualOldCompactLogVector432,XuGap.ActualRepairCompactAngle851.angle,XuGap.ActualU1AdjointAlgebraU01.fund_one]
  rw [h];rfl

theorem actualFirstCompactNativeMIDLogInputReentry432(r:Site N.val→Site (N*2).val)(a:A):
    ∀ᶠ t in 𝓝 (0:ℝ),
      actualOldPhysicalInsertedField432 (fun _=>1) (actualFirstCompactNativeMIDLogInput432 N r a t)=
      actualFirstCompactNativeMIDField432 N r a t:=by
  have hSmall:∀ᶠ t in 𝓝 (0:ℝ),∀e:Link N.val,chord (actualFirstCompactNativeMIDField432 N r a t e)<2:=by
    simp only [Filter.eventually_all]
    intro e
    have hre:ContinuousAt (fun t=>(fundamental (actualFirstCompactNativeMIDField432 N r a t e) 0 0).re) 0:=
      Complex.continuous_re.continuousAt.comp
        (actualFirstCompactOrderedPairEntrySmooth432 (fun c=>a ((r e.1,e.2),c))
          (fun c=>a ((advance (r e.1) e.2,e.2),c)) 0 0).continuous.continuousAt
    have hc:ContinuousAt (fun t=>chord (actualFirstCompactNativeMIDField432 N r a t e)) 0:=by
      simp only [chord,traceReal_eq]
      exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_const.mul hre))
    have h0:actualFirstCompactNativeMIDField432 N r a 0 e=1:=by
      simp [actualFirstCompactNativeMIDField432,actualFirstCompactOrderedPair432,actualOldFrameExpZero432]
    have hc0:chord (actualFirstCompactNativeMIDField432 N r a 0 e)=0:=by
      rw [chord,traceReal_eq,h0,XuGap.ActualU1AdjointAlgebraU01.fund_one];norm_num
    exact hc.eventually_lt (continuousAt_const (x:=(0:ℝ))) (by norm_num [hc0])
  filter_upwards [hSmall] with t h
  funext e
  change actualFrameExpGroup (actualOldCompactLogVector432 (actualFirstCompactNativeMIDField432 N r a t e))*1=_
  rw [mul_one,actualOldCompactLogExp432 _ (h e)]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactNativeMIDLogInputTangent432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompactNativeMIDLogInputReentry432
