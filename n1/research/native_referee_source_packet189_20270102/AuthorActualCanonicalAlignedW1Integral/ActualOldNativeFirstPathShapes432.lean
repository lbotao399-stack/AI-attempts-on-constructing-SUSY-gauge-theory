import ActualOldNativeCompressionCorrectorPaths432
import ActualOldNativeFixedCountableShape432
/-! Actual first old primitive path shapes across held physical fields.
No coefficient equality is asserted; actual old lift/read/weight
preserved for every occurrence, all branch labels retained including
capped bare D^j T^r and grouped error/flat comparison. Used later by
the fixed finite W1 roster. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  ActualOldNativeFixedCountableShape432
noncomputable section
set_option maxHeartbeats 1800000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

def actualOldNativeBareBlockShape432(A B:Op n)(rad:ℕ)(readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeBarePhysicalBlockBank432 A rad readMap stride a)
      (actualOldNativeBarePhysicalBlockBank432 B rad readMap stride a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

def actualOldNativeBareProjectionShape432(cut:NativeSite n)(U V:Config n)(readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeBareInitialCutColorProjectionBank432 cut U readMap stride a)
      (actualOldNativeBareInitialCutColorProjectionBank432 cut V readMap stride a):=by
  let k:=actualOldNativeBareBlockLength432
  let hH:=actualOldNativeBareBlockShape432 (actualOldNativeBareCutH432 cut U) (actualOldNativeBareCutH432 cut V) 1 readMap stride a
  let hT:=actualOldNativeBareBlockShape432 (actualOldNativeBareCutSlack432 cut U) (actualOldNativeBareCutSlack432 cut V) 2 readMap stride a
  let hD:=actualOldNativeBareBlockShape432 (actualOldNativeBareCutCappedPower432 cut U k)
    (actualOldNativeBareCutCappedPower432 cut V k) (2*k) readMap stride a
  unfold actualOldNativeBareInitialCutColorProjectionBank432
  dsimp only
  apply scale _ _
  apply add (refl _)
  apply scale _ _
  apply mul hH
  apply series _ _
  intro j
  apply series _ _
  intro r
  by_cases hr:r<actualOldNativeBareBlockLength432
  · rw [if_pos hr,if_pos hr]
    exact mul (pow hD j) (pow hT r)
  · rw [if_neg hr,if_neg hr]
    exact refl _

def actualOldNativeSmoothColumnShape432(L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeSmoothColorColumn432 L hL hn U cut readMap a)
      (actualOldNativeSmoothColorColumn432 L hL hn V cut readMap a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

def actualOldNativeBandTransportShape432(F G:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeBandTransport432 F U cut readMap stride a)
      (actualOldNativeBandTransport432 G V cut readMap stride a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

def actualOldNativeBandErrorShape432(F G:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(η K:ℝ)(readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeBandError432 F U cut η K readMap stride a)
      (actualOldNativeBandError432 G V cut η K readMap stride a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

def actualOldNativeBandProjectionShape432(F G:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(η K:ℝ)(readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeBandProjection432 F U cut η K readMap stride a)
      (actualOldNativeBandProjection432 G V cut η K readMap stride a):=
  scale _ _ (add (refl _) (mul (actualOldNativeBandTransportShape432 F G U V cut readMap stride a)
    (series _ _ (fun k=>pow (actualOldNativeBandErrorShape432 F G U V cut η K readMap stride a) k))))

def actualOldNativeCorrectorShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ ξ:ℂ)
    (U V:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut readMap a)
      (actualOldNativeCompressionCorrector432 W L hW hL hn ξ V cut readMap a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

variable {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
def actualOldNativeAFShape432(hS:ActualOldNativeFixedCountableShape432 S S')(z w:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeColorAF432 S z) (actualOldNativeColorAF432 S' w) where
  shape i j:=match i with
    | .inl _=>Equiv.refl _
    | .inr q=>(hS.adj).shape q.val j
  sameLift i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact (hS.adj).sameLift q.val j p
  sameReads i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact (hS.adj).sameReads q.val j p
  sameWeight i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact (hS.adj).sameWeight q.val j p

def actualOldNativeAGShape432(hS:ActualOldNativeFixedCountableShape432 S S')(z w:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeColorAG432 S z) (actualOldNativeColorAG432 S' w) where
  shape i j:=match i with
    | .inl q=>hS.shape q.val j
    | .inr _=>Equiv.refl _
  sameLift i j p:=by cases i with
    | inl q=>exact hS.sameLift q.val j p
    | inr q=>rfl
  sameReads i j p:=by cases i with
    | inl q=>exact hS.sameReads q.val j p
    | inr q=>rfl
  sameWeight i j p:=by cases i with
    | inl q=>exact hS.sameWeight q.val j p
    | inr q=>rfl

variable {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
variable {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
variable {A A':ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}

def actualOldNativeGramShape432(hS:ActualOldNativeFixedCountableShape432 S S')
    (hP:ActualOldNativeFixedCountableShape432 P P')(hB:ActualOldNativeFixedCountableShape432 B B')
    (hH:ActualOldNativeFixedCountableShape432 H H')(z w:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeColorGram432 S P B H z) (actualOldNativeColorGram432 S' P' B' H' w):=
  let hRF:=(actualOldNativeAFShape432 hS z w).mul hB
  let hRFsharp:=((actualOldNativeAFShape432 hS (star z) (star w)).mul hB).adj
  let hRG:=actualOldNativeAGShape432 hS z w
  let hRGsharp:=(actualOldNativeAGShape432 hS (star z) (star w)).adj
  let hHc:=(refl _).add (hH.scale (-1) (-1))
  ((hRF.mul hP).mul hRFsharp).add ((hRG.mul hHc).mul hRGsharp)

def actualOldNativeCompressionProductShape432(hS:ActualOldNativeFixedCountableShape432 S S')
    (hP:ActualOldNativeFixedCountableShape432 P P')(hB:ActualOldNativeFixedCountableShape432 B B')
    (hH:ActualOldNativeFixedCountableShape432 H H')(hA:ActualOldNativeFixedCountableShape432 A A')
    (z w ζ ξ:ℂ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeCompressionProduct432 S P B H z ζ A)
      (actualOldNativeCompressionProduct432 S' P' B' H' w ξ A'):=
  ((actualOldNativeGramShape432 hS hP hB hH z w).add ((refl _).scale (-ζ) (-ξ))).mul hA


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionShape432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothColumnShape432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionShape432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectorShape432

#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionProductShape432
