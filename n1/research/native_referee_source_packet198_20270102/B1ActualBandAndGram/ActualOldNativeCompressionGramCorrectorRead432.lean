import ActualOldNativeColorOutputGraphRead432
import ActualOldNativeCompressionCorrectorPaths432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedPathStokes948
open ActualCountablePathReadAgreement432
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
def actualOldNativeColorAFRead432
    {S T:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    (h:ActualCountablePathReadAgreement432 S T agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorAF432 S z) (actualOldNativeColorAF432 T z) agree where
  shape i j:=match i with
    | .inl _=>Equiv.refl _
    | .inr p=>h.adj.shape p.val j
  sameLift i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact h.adj.sameLift q.val j p
  sameReads i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact h.adj.sameReads q.val j p
  sameWeight i j p:=by cases i with
    | inl q=>rfl
    | inr q=>exact h.adj.sameWeight q.val j p
  coefficient i j p hp:=by cases i with
    | inl q=>rfl
    | inr q=>exact congrArg (Complex.exp (z/2) • ·) (h.adj.coefficient q.val j p hp)

def actualOldNativeColorGramRead432
    {S S':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P P' B B':ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H H':ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    (hS:ActualCountablePathReadAgreement432 S S' agree)(hP:ActualCountablePathReadAgreement432 P P' agree)
    (hB:ActualCountablePathReadAgreement432 B B' agree)(hH:ActualCountablePathReadAgreement432 H H' agree)(z:ℂ):
    ActualCountablePathReadAgreement432 (actualOldNativeColorGram432 S P B H z)
      (actualOldNativeColorGram432 S' P' B' H' z) agree :=
  (((actualOldNativeColorAFRead432 hS z).mul hB).mul hP |>.mul
    (((actualOldNativeColorAFRead432 hS (star z)).mul hB).adj)).add
  (((actualOldNativeColorAGRead432 hS z).mul ((refl _).add (hH.scale (-1)))).mul
    ((actualOldNativeColorAGRead432 hS (star z)).adj))

def actualOldNativeCompressionCorrectorRead432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(U V:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm a)
      (actualOldNativeCompressionCorrector432 W L hW hL hn ζ V cut rm a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    let x:=actualOldNativeCompressionFineSite432 L hL hn i
    let route:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)
    have hr:=actualTransportReads U V x route (fun e he=>h e (fun r hr=>
      hp r (List.mem_flatMap.mpr ⟨e,he,hr⟩)))
    change (if _ then _ • actualOldNativeAdjointBlock432 (signedTransport U x route) else 0)=
      (if _ then _ • actualOldNativeAdjointBlock432 (signedTransport V x route) else 0)
    rw [hr] <;> rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorAFRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeColorGramRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionCorrectorRead432
