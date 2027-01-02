import ActualOldNativePhysicalPrimitiveEndpoints432
import ActualOldNativeCompressionPureResidualZero432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

theorem actualOldNativeAFPureEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    {S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    (hs:ActualOldNativePathEndpointMod432 S (fun i=>toNativeSite i.1) (fun j=>toNativeSite (fineCenter L hL hn j.1)))(z:ℂ):
    ActualOldNativePathEndpointMod432 (actualOldNativeColorAF432 S z)
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i)) (fun j=>toNativeSite j.1):=by
  intro i j p hp μ
  cases i with
  | inl i=>
    have h:i.val=j:=by
      by_contra h; exact hp (by simp [actualOldNativeColorAF432,h])
    subst j
    simp [actualOldNativeColorAF432,actualOldNativeCompressionFineSite432]
  | inr i=>exact (hs.adj.scale (Complex.exp (z/2))) i.val j p hp μ
theorem actualOldNativeAGPureEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    {S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    (hs:ActualOldNativePathEndpointMod432 S (fun i=>toNativeSite i.1) (fun j=>toNativeSite (fineCenter L hL hn j.1)))(z:ℂ):
    ActualOldNativePathEndpointMod432 (actualOldNativeColorAG432 S z)
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i)) (fun j=>toNativeSite (fineCenter L hL hn j.1)):=by
  intro i j p hp μ
  cases i with
  | inl i=>exact (hs.scale (Complex.exp (z/2))) i.val j p hp μ
  | inr i=>
    have h:i.val=j:=by
      by_contra h; exact hp (by simp [actualOldNativeColorAG432,h])
    subst j
    simp [actualOldNativeColorAG432,actualOldNativeCompressionFineSite432]

theorem actualOldNativeGramEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    {S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    (hs:ActualOldNativePathEndpointMod432 S (fun i=>toNativeSite i.1) (fun j=>toNativeSite (fineCenter L hL hn j.1)))
    (hp:ActualOldNativePathEndpointMod432 P (fun i=>toNativeSite i.1) (fun j=>toNativeSite j.1))
    (hb:ActualOldNativePathEndpointMod432 B (fun i=>toNativeSite i.1) (fun j=>toNativeSite j.1))
    (hh:ActualOldNativePathEndpointMod432 H (fun i=>toNativeSite (fineCenter L hL hn i.1)) (fun j=>toNativeSite (fineCenter L hL hn j.1)))(z:ℂ):
    ActualOldNativePathEndpointMod432 (actualOldNativeColorGram432 S P B H z)
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i)):=by
  exact ((((actualOldNativeAFPureEndpoint432 L hL hn hs z).mul hb).mul hp).mul
    ((actualOldNativeAFPureEndpoint432 L hL hn hs (star z)).mul hb).adj).add
      (((actualOldNativeAGPureEndpoint432 L hL hn hs z).mul
        ((ActualOldNativePathEndpointMod432.one _).add (hh.scale (-1)))).mul
            (actualOldNativeAGPureEndpoint432 L hL hn hs (star z)).adj)

theorem actualOldNativeCompressionProductEndpoint432(L:ℕ)(hL:0<L)(hn:n=L*m)
    {S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read}
    {P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read}
    {H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read}
    {A:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (hs:ActualOldNativePathEndpointMod432 S (fun i=>toNativeSite i.1) (fun j=>toNativeSite (fineCenter L hL hn j.1)))
    (hp:ActualOldNativePathEndpointMod432 P (fun i=>toNativeSite i.1) (fun j=>toNativeSite j.1))
    (hb:ActualOldNativePathEndpointMod432 B (fun i=>toNativeSite i.1) (fun j=>toNativeSite j.1))
    (hh:ActualOldNativePathEndpointMod432 H (fun i=>toNativeSite (fineCenter L hL hn i.1)) (fun j=>toNativeSite (fineCenter L hL hn j.1)))
    (ha:ActualOldNativePathEndpointMod432 A
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i)))(z ζ:ℂ):
    ActualOldNativePathEndpointMod432 (actualOldNativeCompressionProduct432 S P B H z ζ A)
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i)):=by
  exact ((actualOldNativeGramEndpoint432 L hL hn hs hp hb hh z).add
    ((ActualOldNativePathEndpointMod432.one _).scale (-ζ))).mul ha

theorem actualOldNativeCompressionPureResidualZeroOfEndpoint432
    {A B:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (g:Site n→SU2)(rm:Link n→List Read)(a:ℝ)
    (hp:ActualOldNativePureScalarShape432 h
      (fun i=>g (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>g (actualOldNativeCompressionFineSite432 L hL hn i)))
    (he:ActualOldNativePathEndpointMod432 B
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i))
      (fun i=>toNativeSite (actualOldNativeCompressionFineSite432 L hL hn i)))
    (i j:ActualOldNativeSpinCompression432 n m)(p:A.Path i j):
    (actualOldNativeCompressionGroupedResidual432
      ⟨A,B,h.shape,h.sameLift⟩ L hL hn (gaugeFrame g (fun _=>1)) rm a).coeff i j p=0:=by
  apply actualOldNativeCompressionPureResidualZero432 h L hL hn g rm a hp
  intro i j p hnz
  rw [h.sameLift i j p]
  exact actualOldNativePathEndpointCanonical432 he i j (h.shape i j p) hnz
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionPureResidualZeroOfEndpoint432
