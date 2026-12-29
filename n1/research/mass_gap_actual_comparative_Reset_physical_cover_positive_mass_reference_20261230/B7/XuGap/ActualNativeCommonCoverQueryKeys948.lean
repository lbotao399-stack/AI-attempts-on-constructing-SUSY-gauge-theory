import XuGap.ActualNativeCoverPhysicalChart948
import XuGap.ActualStationaryShortChartRepeatedDeck944

/-! A single retained complete common lift gives exactly the same
equivalence relation on physical forward link queries in both
finite periods. Repeated or reversed path occurrences are not
independent Haar coordinates. -/
namespace XuGap.ActualNativeCommonCoverQueryKeys948
open XuGap.MagneticGrid
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryCommonLiftForward944
open XuGap.ActualStationaryShortChartRepeatedDeck944
open XuGap.ActualStationaryReflectedBandWidth948
open XuGap.ActualNativeRepairShortChart948
variable {n m:ℕ} [NeZero n] [NeZero m] {X I:Type}
noncomputable section

omit [NeZero m] in
theorem lifted_query_key (root:FlatSite n)(p:X→Index)
    (x y:I→X)(s:I→Step)(hstep:∀ t,p (y t)=p (x t)+stepVector (s t))(t:I):
    occurrenceQuery (liftedSite root p) x s t=
      ((neutralSite n).symm (liftedSite root p (baseLabel x y s t)),(turnStep (s t)).1):=by
  apply Prod.ext
  · have he:=liftedSite_step root p (x t) (y t) (s t) (hstep t)
    exact actualForwardBase (liftedSite root p) (x t) (y t) (s t) he.symm
  · rfl

omit [NeZero m] in
theorem query_key_iff (root:FlatSite n)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hshort:2*R<(n:ℤ))
    (x y:I→X)(s:I→Step)(hstep:∀ t,p (y t)=p (x t)+stepVector (s t))(i j:I):
    occurrenceQuery (liftedSite root p) x s i=occurrenceQuery (liftedSite root p) x s j ↔
    p (baseLabel x y s i)=p (baseLabel x y s j) ∧
      (turnStep (s i)).1=(turnStep (s j)).1:=by
  rw [lifted_query_key root p x y s hstep i,lifted_query_key root p x y s hstep j]
  constructor
  · intro h
    have hv:= (neutralSite n).symm.injective (congrArg Prod.fst h)
    have hp:=sup_lift_unique root _ _ R R hv (hb _) (hb _) (by omega)
    exact ⟨hp,congrArg Prod.snd h⟩
  · rintro ⟨hp,hs⟩
    exact Prod.ext (congrArg ((neutralSite n).symm ∘ torusShift n root) hp) hs

theorem actual_common_query_key_iff (r:FlatSite n)(q:FlatSite m)(p:X→Index)(R:ℤ)
    (hb:∀ x i,|p x i|≤R)(hn:2*R<(n:ℤ))(hm:2*R<(m:ℤ))
    (x y:I→X)(s:I→Step)(hstep:∀ t,p (y t)=p (x t)+stepVector (s t))(i j:I):
    occurrenceQuery (liftedSite r p) x s i=occurrenceQuery (liftedSite r p) x s j ↔
    occurrenceQuery (liftedSite q p) x s i=occurrenceQuery (liftedSite q p) x s j:=
  (query_key_iff r p R hb hn x y s hstep i j).trans
    (query_key_iff q p R hb hm x y s hstep i j).symm

end
end XuGap.ActualNativeCommonCoverQueryKeys948

#print axioms XuGap.ActualNativeCommonCoverQueryKeys948.lifted_query_key
#print axioms XuGap.ActualNativeCommonCoverQueryKeys948.query_key_iff
#print axioms XuGap.ActualNativeCommonCoverQueryKeys948.actual_common_query_key_iff
