import ActualOldNativeRawLocalTreeAdditiveGauge432
import ActualOldNativeRawLocalTreeGaugeMeasure432
/-! Exact additive coordinate changes between two actual local tree
slices sharing the same coarse roots. The same construction is linear
over any commutative ring, in particular ℤ and ℝ, and mutual inverse
follows from the true projectors. No physical quadratic form is assumed. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {K:Type*}[CommRing K]

theorem actualOldRawSignedAddSumAdd432(A B:Link N.val→K)(x:Site N.val)(p:List Step):
    actualOldRawSignedAddSum432 (fun e=>A e+B e) x p=
      actualOldRawSignedAddSum432 A x p+actualOldRawSignedAddSum432 B x p:=by
  induction p generalizing x with
  | nil=>simp [actualOldRawSignedAddSum432]
  | cons s p ih=>
    cases s <;> simp only [actualOldRawSignedAddSum432,actualOldRawSignedAddStep432,ih] <;> abel

theorem actualOldRawSignedAddSumMul432(r:K)(A:Link N.val→K)(x:Site N.val)(p:List Step):
    actualOldRawSignedAddSum432 (fun e=>r*A e) x p=
      r*actualOldRawSignedAddSum432 A x p:=by
  induction p generalizing x with
  | nil=>simp [actualOldRawSignedAddSum432]
  | cons s p ih=>
    cases s <;> simp only [actualOldRawSignedAddSum432,actualOldRawSignedAddStep432,ih] <;> ring

variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
variable (tag:Site M.val→FrameOrder)

theorem actualOldRawLocalTreeAddGaugeAdd432(A B:Link N.val→K):
    actualOldRawLocalTreeAddGauge432 step hn tag (fun e=>A e+B e)=
      fun e=>actualOldRawLocalTreeAddGauge432 step hn tag A e+
        actualOldRawLocalTreeAddGauge432 step hn tag B e:=by
  funext e
  unfold actualOldRawLocalTreeAddGauge432 actualOldRawAddGradient432 actualOldRawLocalTreeAddPotential432
  rw [actualOldRawSignedAddSumAdd432,actualOldRawSignedAddSumAdd432]
  ring

theorem actualOldRawLocalTreeAddGaugeMul432(r:K)(A:Link N.val→K):
    actualOldRawLocalTreeAddGauge432 step hn tag (fun e=>r*A e)=
      fun e=>r*actualOldRawLocalTreeAddGauge432 step hn tag A e:=by
  funext e
  unfold actualOldRawLocalTreeAddGauge432 actualOldRawAddGradient432 actualOldRawLocalTreeAddPotential432
  rw [actualOldRawSignedAddSumMul432,actualOldRawSignedAddSumMul432]
  ring

def actualOldRawLocalFillFreeAdd432(v:RawLocalFreeEdge432 step hn tag→K):Link N.val→K:=
  fun e=>if h:¬actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true then v ⟨e,h⟩ else 0

theorem actualOldRawLocalFillFreeAddMaskZero432(v:RawLocalFreeEdge432 step hn tag→K)(e:Link N.val)
    (h:actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true):
    actualOldRawLocalFillFreeAdd432 step hn tag v e=0:=by
  simp [actualOldRawLocalFillFreeAdd432,h]

theorem actualOldRawLocalFillFreeAddRead432(v:RawLocalFreeEdge432 step hn tag→K)
    (e:RawLocalFreeEdge432 step hn tag):
    actualOldRawLocalFillFreeAdd432 step hn tag v e.1=v e:=by
  simp [actualOldRawLocalFillFreeAdd432,e.2]

theorem actualOldRawLocalFillFreeAddAdd432(a b:RawLocalFreeEdge432 step hn tag→K):
    actualOldRawLocalFillFreeAdd432 step hn tag (a+b)=
      fun e=>actualOldRawLocalFillFreeAdd432 step hn tag a e+
        actualOldRawLocalFillFreeAdd432 step hn tag b e:=by
  funext e
  by_cases h:¬actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true
  · simp [actualOldRawLocalFillFreeAdd432,h]
  · simp [actualOldRawLocalFillFreeAdd432,h]

theorem actualOldRawLocalFillFreeAddMul432(r:K)(a:RawLocalFreeEdge432 step hn tag→K):
    actualOldRawLocalFillFreeAdd432 step hn tag (r•a)=
      fun e=>r*actualOldRawLocalFillFreeAdd432 step hn tag a e:=by
  funext e
  by_cases h:¬actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true
  · simp [actualOldRawLocalFillFreeAdd432,h,smul_eq_mul]
  · simp [actualOldRawLocalFillFreeAdd432,h]

theorem actualOldRawLocalFillFreeAddGauge432(A:Link N.val→K):
    actualOldRawLocalFillFreeAdd432 step hn tag
      (fun e=>actualOldRawLocalTreeAddGauge432 step hn tag A e.1)=
      actualOldRawLocalTreeAddGauge432 step hn tag A:=by
  funext e
  by_cases h:actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true
  · simp [actualOldRawLocalFillFreeAdd432,h,actualOldRawLocalTreeAddGaugeMaskZero432 step hn tag A e h]
  · simp [actualOldRawLocalFillFreeAdd432,h]

variable (tag₂:Site M.val→FrameOrder)
def actualOldRawLocalTreeAddChange432:
    (RawLocalFreeEdge432 step hn tag→K)→ₗ[K](RawLocalFreeEdge432 step hn tag₂→K) where
  toFun a e:=actualOldRawLocalTreeAddGauge432 step hn tag₂ (actualOldRawLocalFillFreeAdd432 step hn tag a) e.1
  map_add' a b:=by
    funext e
    change actualOldRawLocalTreeAddGauge432 step hn tag₂ (actualOldRawLocalFillFreeAdd432 step hn tag (a+b)) e.1=_
    rw [actualOldRawLocalFillFreeAddAdd432,actualOldRawLocalTreeAddGaugeAdd432]
    rfl
  map_smul' r a:=by
    funext e
    change actualOldRawLocalTreeAddGauge432 step hn tag₂ (actualOldRawLocalFillFreeAdd432 step hn tag (r•a)) e.1=_
    rw [actualOldRawLocalFillFreeAddMul432,actualOldRawLocalTreeAddGaugeMul432]
    rfl

theorem actualOldRawLocalTreeAddChangeInverse432:
    Function.LeftInverse (actualOldRawLocalTreeAddChange432 (K:=K) step hn tag₂ tag)
      (actualOldRawLocalTreeAddChange432 (K:=K) step hn tag tag₂):=by
  intro a
  funext e
  change actualOldRawLocalTreeAddGauge432 step hn tag
    (actualOldRawLocalFillFreeAdd432 step hn tag₂
      (fun e'=>actualOldRawLocalTreeAddGauge432 step hn tag₂ (actualOldRawLocalFillFreeAdd432 step hn tag a) e'.1)) e.1=a e
  rw [actualOldRawLocalFillFreeAddGauge432,actualOldRawLocalTreeAddGaugeAbsorb432,
    actualOldRawLocalTreeAddGaugeFixed432 step hn tag _ (actualOldRawLocalFillFreeAddMaskZero432 step hn tag a)]
  exact actualOldRawLocalFillFreeAddRead432 step hn tag a e

def actualOldRawLocalTreeAddLinearEquiv432:
    (RawLocalFreeEdge432 step hn tag→K)≃ₗ[K](RawLocalFreeEdge432 step hn tag₂→K):=
  LinearEquiv.ofLinear (actualOldRawLocalTreeAddChange432 step hn tag tag₂)
    (actualOldRawLocalTreeAddChange432 step hn tag₂ tag)
    (LinearMap.ext (actualOldRawLocalTreeAddChangeInverse432 step hn tag₂ tag))
    (LinearMap.ext (actualOldRawLocalTreeAddChangeInverse432 step hn tag tag₂))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeAddChangeInverse432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeAddLinearEquiv432
