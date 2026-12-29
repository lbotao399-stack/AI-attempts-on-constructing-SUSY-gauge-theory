import XuGap.ActualStationaryPhysicalChartDeck944

/-! One true short first-period tree chart and complete finite
physical forward occurrence roster determine the actual local
corrected fundamental Config for every retained original route.
No second deck registration, no fitted path or target matrix. -/
namespace XuGap.ActualStationaryActualShortMagneticRead944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryFundamentalDeckWord944
open XuGap.ActualStationaryNativeFundamentalDeckWord944
open XuGap.ActualStationaryCorrectedPathRead944
open XuGap.ActualStationaryLocalCorrectedFundamental944
open XuGap.ActualStationaryShortChartRepeatedDeck944
open XuGap.ActualStationaryFixedPeriodShortChart948
open XuGap.ActualStationaryPhysicalChartDeck944
noncomputable section
variable {n:ℕ} [NeZero n] {X I:Type*}

def occurrencePath (next:X→Step→X) (x y:I→X) (s:I→Step):X→List Step→Prop
 | _,[]=>True
 | z,t::l=>(∃ i,x i=z ∧ y i=next z t ∧ s i=t) ∧
    occurrencePath next x y s (next z t) l

theorem actualShortMagnetic_covers (hn:2≤n) (r:FlatSite n) (v:X→FlatSite n)
    {R E:ℝ} (T:RootedShortChart r v R) (hshort:2*R+E<(n:ℝ))
    (A:Config n) (next:X→Step→X) (x y:I→X) (s:I→Step)
    (h:∀ i,torusShift n (v (x i)) (stepVector (s i))=v (y i))
    (hl:∀ i,indexLength (stepVector (s i))≤E)
    (z:X) (l:List Step) (hc:occurrencePath next x y s z l):
    coversPath A (occurrenceQuery v x s) (occurrenceDeck T.p (actualChartDeck r) x y s)
      (actualChartDeck r (T.p z)) (v z) l:=by
  induction l generalizing z with
  | nil=>trivial
  | cons t l ih=>
    obtain ⟨⟨i,hx,hy,hs⟩,ht⟩:=hc
    have hed:torusShift n (v z) (stepVector t)=v (next z t):=by
      simpa only [hx,hy,hs] using h i
    have hlen:indexLength (stepVector t)≤E:=by simpa only [hs] using hl i
    have hp:T.p z+stepVector t=T.p (next z t):=T.edge_lift hshort z (next z t) _ hed hlen
    have hbase:occurrenceDeck T.p (actualChartDeck r) x y s i=
      positiveBaseDeck (actualChartDeck r (T.p z)) (actualDeckEdge A (v z) t):=by
      have hq:=actualChartDeck_positiveBase hn r (T.p z) A t
      rw [T.endpoint z] at hq
      unfold occurrenceDeck baseLabel
      rw [hx,hy,hs,hq]
      split <;> simp [hp]
    refine ⟨⟨i,by simp [occurrenceQuery,hx,hs],hbase⟩,?_⟩
    have hnxt:=actualChartDeck_step hn r (T.p z) A t
    rw [hp,T.endpoint z] at hnxt
    rw [←hnxt,hed]
    exact ih _ ht

theorem actualShortMagneticRead (hn:2≤n) (r:FlatSite n) (v:X→FlatSite n)
    {R E:ℝ} (T:RootedShortChart r v R) (hshort:2*R+E<(n:ℝ)) (huniq:2*R<(n:ℝ))
    (A:Config n) (next:X→Step→X) (x y:I→X) (s:I→Step)
    (h:∀ i,torusShift n (v (x i)) (stepVector (s i))=v (y i))
    (hl:∀ i,indexLength (stepVector (s i))≤E)
    (z:X) (l:List Step) (hc:occurrencePath next x y s z l):
    physicalWord (actualChartDeck r (T.p z)) (actualDeckRoster A (v z) l)=
      fundamentalPath (localCorrected A (occurrenceQuery v x s)
        (occurrenceDeck T.p (actualChartDeck r) x y s)) (v z) l:=
  truePhysicalPath_locallyRead A (occurrenceQuery v x s) (occurrenceDeck T.p (actualChartDeck r) x y s)
    (repeatedQuery_sameDeck r v T huniq (actualChartDeck r) x y s h) _ (v z) l
    (actualShortMagnetic_covers hn r v T hshort A next x y s h hl z l hc)

end
end XuGap.ActualStationaryActualShortMagneticRead944
#print axioms XuGap.ActualStationaryActualShortMagneticRead944.actualShortMagnetic_covers
#print axioms XuGap.ActualStationaryActualShortMagneticRead944.actualShortMagneticRead
