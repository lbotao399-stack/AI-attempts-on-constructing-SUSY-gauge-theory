import ActualOldNativeLocalPhysicalLog432
import ActualOldNativeHeldPairCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
abbrev ActualOldNativeLocalPrimitiveRead432 (n m:ℕ):=Link n ⊕ (Link n ⊕ Link m)
local instance : DecidableEq (ActualOldNativeLocalPrimitiveRead432 n m):=Classical.decEq _
abbrev ActualOldNativeLocalPrimitiveChart432 (n m:ℕ):=
  (Link n×Fin 3→ℝ) × ((Link n×Fin 3→ℝ) × (Link m×Fin 3→ℝ))
def actualOldNativeLocalColumnRead432(e:Link n):List (ActualOldNativeLocalPrimitiveRead432 n m):=[.inl e]
def actualOldNativeLocalAlignedRead432(e:Link n):List (ActualOldNativeLocalPrimitiveRead432 n m):=[.inr (.inl e)]
def actualOldNativeLocalCoarseRead432(e:Link m):List (ActualOldNativeLocalPrimitiveRead432 n m):=[.inr (.inr e)]
def actualOldNativeLocalPrimitiveLog432(p:ActualOldNativeHeldPair432 n m)(S:Finset (ActualOldNativeLocalPrimitiveRead432 n m)):
    ActualOldNativeLocalPrimitiveChart432 n m:=
  ⟨actualOldNativeLocalPhysicalLog432 p.Vcolumn (Finset.univ.filter fun e=>Sum.inl e∈S),
    actualOldNativeLocalPhysicalLog432 p.Vf (Finset.univ.filter fun e=>Sum.inr (Sum.inl e)∈S),
    actualOldNativeLocalPhysicalLog432 p.Ustar (Finset.univ.filter fun e=>Sum.inr (Sum.inr e)∈S)⟩
def actualOldNativeLocalPrimitiveExp432(v:ActualOldNativeLocalPrimitiveChart432 n m):ActualOldNativeHeldPair432 n m:=
  ⟨fun _=>1,fun e=>actualFrameExpGroup (fun c=>v.2.2 (e,c)),
    fun e=>actualFrameExpGroup (fun c=>v.2.1 (e,c)),fun e=>actualFrameExpGroup (fun c=>v.1 (e,c))⟩
def actualOldNativeLocalPrimitiveChord432(p:ActualOldNativeHeldPair432 n m)(e:ActualOldNativeLocalPrimitiveRead432 n m):ℝ:=
  match e with
  | .inl e=>chord (p.Vcolumn e)
  | .inr (.inl e)=>chord (p.Vf e)
  | .inr (.inr e)=>chord (p.Ustar e)
theorem actualOldNativeLocalPrimitiveLogPrice432(p:ActualOldNativeHeldPair432 n m)
    (S:Finset (ActualOldNativeLocalPrimitiveRead432 n m))(δ:ℝ)(hδ0:0≤δ)(hδ:δ<2)
    (h:∀e∈S,actualOldNativeLocalPrimitiveChord432 p e≤δ):
    ‖actualOldNativeLocalPrimitiveLog432 p S‖≤(Real.pi/2)*δ:=by
  have hX:=actualOldNativeLocalPhysicalLogNorm432 p.Vcolumn (Finset.univ.filter fun e=>Sum.inl e∈S)
    δ hδ0 hδ (fun e he=>h (.inl e) (Finset.mem_filter.mp he).2)
  have hF:=actualOldNativeLocalPhysicalLogNorm432 p.Vf (Finset.univ.filter fun e=>Sum.inr (Sum.inl e)∈S)
    δ hδ0 hδ (fun e he=>h (.inr (.inl e)) (Finset.mem_filter.mp he).2)
  have hC:=actualOldNativeLocalPhysicalLogNorm432 p.Ustar (Finset.univ.filter fun e=>Sum.inr (Sum.inr e)∈S)
    δ hδ0 hδ (fun e he=>h (.inr (.inr e)) (Finset.mem_filter.mp he).2)
  simp only [actualOldNativeLocalPrimitiveLog432,Prod.norm_def]
  exact max_le hX (max_le hF hC)
theorem actualOldNativeLocalPrimitiveLogExact432(p:ActualOldNativeHeldPair432 n m)
    (S:Finset (ActualOldNativeLocalPrimitiveRead432 n m))(δ:ℝ)(hδ:δ<2)
    (h:∀e∈S,actualOldNativeLocalPrimitiveChord432 p e≤δ):
    let q:=actualOldNativeLocalPrimitiveExp432 (actualOldNativeLocalPrimitiveLog432 p S)
    (∀e:Link n,Sum.inl e∈S→q.Vcolumn e=p.Vcolumn e)∧
    (∀e:Link n,Sum.inr (Sum.inl e)∈S→q.Vf e=p.Vf e)∧
    (∀e:Link m,Sum.inr (Sum.inr e)∈S→q.Ustar e=p.Ustar e):=by
  have hX:=actualOldNativeLocalPhysicalLogRead432 p.Vcolumn (Finset.univ.filter fun e=>Sum.inl e∈S)
    δ hδ (fun e he=>h (.inl e) (Finset.mem_filter.mp he).2)
  have hF:=actualOldNativeLocalPhysicalLogRead432 p.Vf (Finset.univ.filter fun e=>Sum.inr (Sum.inl e)∈S)
    δ hδ (fun e he=>h (.inr (.inl e)) (Finset.mem_filter.mp he).2)
  have hC:=actualOldNativeLocalPhysicalLogRead432 p.Ustar (Finset.univ.filter fun e=>Sum.inr (Sum.inr e)∈S)
    δ hδ (fun e he=>h (.inr (.inr e)) (Finset.mem_filter.mp he).2)
  exact ⟨fun e he=>hX e (Finset.mem_filter.mpr ⟨Finset.mem_univ e,he⟩),
    fun e he=>hF e (Finset.mem_filter.mpr ⟨Finset.mem_univ e,he⟩),
    fun e he=>hC e (Finset.mem_filter.mpr ⟨Finset.mem_univ e,he⟩)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPrimitiveLogPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLocalPrimitiveLogExact432
