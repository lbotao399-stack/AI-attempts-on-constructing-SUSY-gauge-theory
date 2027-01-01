import ActualOldNativeRawLocalTreeAdditiveLinearEquiv432
import ActualOldNativeRawLocalTreeCardinality432
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Int.Order.Units
/-! Literal additive free-slice change has an integer matrix and
integer inverse, hence determinant ±1 after an actual equal-card
enumeration. The real coordinate matrix is the entrywise cast of the
same integer one; no unrelated real linear map or new physical tree. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldRawSignedAddSumCast432(A:Link N.val→ℤ)(x:Site N.val)(p:List Step):
    (actualOldRawSignedAddSum432 (G:=ℤ) A x p:ℝ)=
      actualOldRawSignedAddSum432 (fun e=>(A e:ℝ)) x p:=by
  induction p generalizing x with
  | nil=>simp [actualOldRawSignedAddSum432]
  | cons s p ih=>cases s <;> simp [actualOldRawSignedAddSum432,actualOldRawSignedAddStep432,ih]

variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
variable (tag tag₂:Site M.val→FrameOrder)
local notation "F₁" => RawLocalFreeEdge432 step hn tag
local notation "F₂" => RawLocalFreeEdge432 step hn tag₂
local instance : Fintype F₁:=Fintype.ofFinite _
local instance : Fintype F₂:=Fintype.ofFinite _
local instance : DecidableEq F₁:=Classical.decEq _
local instance : DecidableEq F₂:=Classical.decEq _

def actualOldRawLocalTreeFreeReindex432:F₁≃F₂:=
  Fintype.equivOfCardEq ((actualOldRawLocalFreeCardinality432 step hn tag).trans
    (actualOldRawLocalFreeCardinality432 step hn tag₂).symm)

theorem actualOldRawLocalTreeAddPotentialCast432(A:Link N.val→ℤ)(x:Site N.val):
    (actualOldRawLocalTreeAddPotential432 (G:=ℤ) step hn tag A x:ℝ)=
      actualOldRawLocalTreeAddPotential432 step hn tag (fun e=>(A e:ℝ)) x:=
  actualOldRawSignedAddSumCast432 A _ _

theorem actualOldRawLocalTreeAddGaugeCast432(A:Link N.val→ℤ)(e:Link N.val):
    (actualOldRawLocalTreeAddGauge432 (G:=ℤ) step hn tag A e:ℝ)=
      actualOldRawLocalTreeAddGauge432 step hn tag (fun e=>(A e:ℝ)) e:=by
  unfold actualOldRawLocalTreeAddGauge432 actualOldRawAddGradient432
  simp only [Int.cast_sub,actualOldRawLocalTreeAddPotentialCast432]

theorem actualOldRawLocalFillFreeAddCast432(a:F₁→ℤ)(e:Link N.val):
    (actualOldRawLocalFillFreeAdd432 (K:=ℤ) step hn tag a e:ℝ)=
      actualOldRawLocalFillFreeAdd432 step hn tag (fun e=>(a e:ℝ)) e:=by
  by_cases h:¬actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e=true
  · simp [actualOldRawLocalFillFreeAdd432,h]
  · simp [actualOldRawLocalFillFreeAdd432,h]

theorem actualOldRawLocalTreeAddChangeCast432(a:F₁→ℤ)(e:F₂):
    (actualOldRawLocalTreeAddChange432 (K:=ℤ) step hn tag tag₂ a e:ℝ)=
      actualOldRawLocalTreeAddChange432 step hn tag tag₂ (fun e=>(a e:ℝ)) e:=by
  change (actualOldRawLocalTreeAddGauge432 (G:=ℤ) step hn tag₂ (actualOldRawLocalFillFreeAdd432 (K:=ℤ) step hn tag a) e.1:ℝ)=
    actualOldRawLocalTreeAddGauge432 step hn tag₂ (actualOldRawLocalFillFreeAdd432 step hn tag (fun e=>(a e:ℝ))) e.1
  rw [actualOldRawLocalTreeAddGaugeCast432]
  have h:(fun e=>(actualOldRawLocalFillFreeAdd432 (K:=ℤ) step hn tag a e:ℝ))=
      actualOldRawLocalFillFreeAdd432 step hn tag (fun e=>(a e:ℝ)):=by
    funext e
    exact actualOldRawLocalFillFreeAddCast432 step hn tag a e
  rw [h]

def actualOldRawLocalTreeSquareChange432(K:Type*)[CommRing K](e:F₁≃F₂):
    (F₁→K)≃ₗ[K](F₁→K):=
  (actualOldRawLocalTreeAddLinearEquiv432 (K:=K) step hn tag tag₂).trans
    (LinearEquiv.funCongrLeft K K e)

def actualOldRawLocalTreeChangeMatrix432(K:Type*)[CommRing K](e:F₁≃F₂):Matrix F₁ F₁ K:=
  LinearMap.toMatrix' (actualOldRawLocalTreeSquareChange432 step hn tag tag₂ K e).toLinearMap

theorem actualOldRawLocalTreeIntegerChangeDetUnit432(e:F₁≃F₂):
    IsUnit (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℤ e).det:=by
  unfold actualOldRawLocalTreeChangeMatrix432
  rw [LinearMap.det_toMatrix']
  exact (actualOldRawLocalTreeSquareChange432 step hn tag tag₂ ℤ e).isUnit_det'

theorem actualOldRawLocalTreeIntegerChangeDetSign432(e:F₁≃F₂):
    (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℤ e).det=1∨
    (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℤ e).det= -1:=
  Int.isUnit_iff.mp (actualOldRawLocalTreeIntegerChangeDetUnit432 step hn tag tag₂ e)

theorem actualOldRawLocalTreeChangeMatrixCast432(e:F₁≃F₂):
    (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℤ e).map (fun z=>(z:ℝ))=
      actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℝ e:=by
  ext i j
  simp only [actualOldRawLocalTreeChangeMatrix432,Matrix.map_apply,LinearMap.toMatrix'_apply]
  change (actualOldRawLocalTreeAddChange432 (K:=ℤ) step hn tag tag₂ (Pi.single j (1:ℤ)) (e i):ℝ)=
    actualOldRawLocalTreeAddChange432 step hn tag tag₂ (Pi.single j (1:ℝ)) (e i)
  have hs:(fun x=>((Pi.single j (1:ℤ):F₁→ℤ) x:ℝ))=Pi.single j (1:ℝ):=by
    funext x
    by_cases h:x=j <;> simp [Pi.single_apply,h]
  rw [actualOldRawLocalTreeAddChangeCast432,hs]

theorem actualOldRawLocalTreeRealChangeDetSign432(e:F₁≃F₂):
    (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℝ e).det=1∨
    (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℝ e).det= -1:=by
  have hd:=Int.cast_det (R:=ℝ) (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℤ e)
  rw [actualOldRawLocalTreeChangeMatrixCast432] at hd
  rcases actualOldRawLocalTreeIntegerChangeDetSign432 step hn tag tag₂ e with h|h
  · left;rw [←hd,h];norm_num
  · right;rw [←hd,h];norm_num

theorem actualOldRawLocalTreeRealChangeDetSquare432(e:F₁≃F₂):
    (actualOldRawLocalTreeChangeMatrix432 step hn tag tag₂ ℝ e).det^2=1:=by
  rcases actualOldRawLocalTreeRealChangeDetSign432 step hn tag tag₂ e with h|h <;> rw [h] <;> norm_num

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeIntegerChangeDetSign432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeChangeMatrixCast432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeRealChangeDetSquare432
