import ActualOldNativeRawLocalTreeIntegerChange432
/-! True all-three-color physical free-link slice change. Each color
uses the same literal additive tree map. The product-indexed integral
coordinate transform has an integer inverse and determinant ±1,
and its real matrix is exactly the same entrywise cast. This is
geometric volume control, not a proof of flat physical Gram
congruence (which is a separate exact source). -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
variable (tag tag₂:Site M.val→FrameOrder)
local notation "F₁" => RawLocalFreeEdge432 step hn tag
local notation "F₂" => RawLocalFreeEdge432 step hn tag₂
abbrev actualOldRawLocalFreeColor432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)(tag:Site M.val→FrameOrder):Type:=
  RawLocalFreeEdge432 step hn tag×Fin 3
local notation "C₁" => actualOldRawLocalFreeColor432 step hn tag
local notation "C₂" => actualOldRawLocalFreeColor432 step hn tag₂
local instance : Fintype F₁:=Fintype.ofFinite _
local instance : Fintype F₂:=Fintype.ofFinite _
local instance : DecidableEq F₁:=Classical.decEq _
local instance : DecidableEq F₂:=Classical.decEq _
variable {K:Type*}[CommRing K]

def actualOldRawLocalTreeColorChange432:(C₁→K)→ₗ[K](C₂→K) where
  toFun a e:=actualOldRawLocalTreeAddChange432 step hn tag tag₂ (fun l=>a (l,e.2)) e.1
  map_add' a b:=by
    funext e
    change actualOldRawLocalTreeAddChange432 step hn tag tag₂ (fun l=>a (l,e.2)+b (l,e.2)) e.1=_
    have h:(fun l:F₁=>a (l,e.2)+b (l,e.2))=(fun l=>a (l,e.2))+(fun l=>b (l,e.2)):=rfl
    rw [h,map_add]
    rfl
  map_smul' r a:=by
    funext e
    change actualOldRawLocalTreeAddChange432 step hn tag tag₂ (fun l=>r*a (l,e.2)) e.1=_
    have h:(fun l:F₁=>r*a (l,e.2))=r•(fun l=>a (l,e.2)):=rfl
    rw [h,map_smul]
    rfl

theorem actualOldRawLocalTreeColorChangeInverse432:
    Function.LeftInverse (actualOldRawLocalTreeColorChange432 (K:=K) step hn tag₂ tag)
      (actualOldRawLocalTreeColorChange432 (K:=K) step hn tag tag₂):=by
  intro a
  funext e
  change actualOldRawLocalTreeAddChange432 step hn tag₂ tag
    (fun l=>actualOldRawLocalTreeAddChange432 step hn tag tag₂ (fun k=>a (k,e.2)) l) e.1=a e
  exact congrFun (actualOldRawLocalTreeAddChangeInverse432 (K:=K) step hn tag tag₂ (fun l=>a (l,e.2))) e.1

def actualOldRawLocalTreeColorLinearEquiv432:(C₁→K)≃ₗ[K](C₂→K):=
  LinearEquiv.ofLinear (actualOldRawLocalTreeColorChange432 step hn tag tag₂)
    (actualOldRawLocalTreeColorChange432 step hn tag₂ tag)
    (LinearMap.ext (actualOldRawLocalTreeColorChangeInverse432 step hn tag₂ tag))
    (LinearMap.ext (actualOldRawLocalTreeColorChangeInverse432 step hn tag tag₂))

theorem actualOldRawLocalTreeColorChangeCast432(a:C₁→ℤ)(e:C₂):
    (actualOldRawLocalTreeColorChange432 (K:=ℤ) step hn tag tag₂ a e:ℝ)=
      actualOldRawLocalTreeColorChange432 step hn tag tag₂ (fun e=>(a e:ℝ)) e:=
  actualOldRawLocalTreeAddChangeCast432 step hn tag tag₂ (fun l=>a (l,e.2)) e.1

def actualOldRawLocalTreeColorSquareChange432(K:Type*)[CommRing K](e:F₁≃F₂):
    (C₁→K)≃ₗ[K](C₁→K):=
  (actualOldRawLocalTreeColorLinearEquiv432 (K:=K) step hn tag tag₂).trans
    (LinearEquiv.funCongrLeft K K (e.prodCongr (Equiv.refl (Fin 3))))

def actualOldRawLocalTreeColorChangeMatrix432(K:Type*)[CommRing K](e:F₁≃F₂):Matrix C₁ C₁ K:=
  LinearMap.toMatrix' (actualOldRawLocalTreeColorSquareChange432 step hn tag tag₂ K e).toLinearMap

theorem actualOldRawLocalTreeColorIntegerDetUnit432(e:F₁≃F₂):
    IsUnit (actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℤ e).det:=by
  unfold actualOldRawLocalTreeColorChangeMatrix432
  rw [LinearMap.det_toMatrix']
  exact (actualOldRawLocalTreeColorSquareChange432 step hn tag tag₂ ℤ e).isUnit_det'

theorem actualOldRawLocalTreeColorMatrixCast432(e:F₁≃F₂):
    (actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℤ e).map (fun z=>(z:ℝ))=
      actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℝ e:=by
  ext i j
  simp only [actualOldRawLocalTreeColorChangeMatrix432,Matrix.map_apply,LinearMap.toMatrix'_apply]
  change (actualOldRawLocalTreeColorChange432 (K:=ℤ) step hn tag tag₂ (Pi.single j (1:ℤ)) (e i.1,i.2):ℝ)=
    actualOldRawLocalTreeColorChange432 step hn tag tag₂ (Pi.single j (1:ℝ)) (e i.1,i.2)
  have hs:(fun x=>((Pi.single j (1:ℤ):C₁→ℤ) x:ℝ))=Pi.single j (1:ℝ):=by
    funext x
    by_cases h:x=j <;> simp [Pi.single_apply,h]
  rw [actualOldRawLocalTreeColorChangeCast432,hs]

theorem actualOldRawLocalTreeColorRealDetSign432(e:F₁≃F₂):
    (actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℝ e).det=1∨
    (actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℝ e).det= -1:=by
  have hd:=Int.cast_det (R:=ℝ) (actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℤ e)
  rw [actualOldRawLocalTreeColorMatrixCast432] at hd
  rcases Int.isUnit_iff.mp (actualOldRawLocalTreeColorIntegerDetUnit432 step hn tag tag₂ e) with h|h
  · left;rw [←hd,h];norm_num
  · right;rw [←hd,h];norm_num

theorem actualOldRawLocalTreeColorRealDetSquare432(e:F₁≃F₂):
    (actualOldRawLocalTreeColorChangeMatrix432 step hn tag tag₂ ℝ e).det^2=1:=by
  rcases actualOldRawLocalTreeColorRealDetSign432 step hn tag tag₂ e with h|h <;> rw [h] <;> norm_num

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeColorChangeInverse432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeColorLinearEquiv432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeColorIntegerDetUnit432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeColorMatrixCast432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalTreeColorRealDetSquare432
