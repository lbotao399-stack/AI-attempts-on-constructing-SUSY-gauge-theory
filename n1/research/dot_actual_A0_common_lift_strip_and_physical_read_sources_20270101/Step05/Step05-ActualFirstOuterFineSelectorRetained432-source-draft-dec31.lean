import Step05ActualFirstOuterLiveSignedPrSmall432
import Step05ActualFirstRegisteredSelectorDistance432
import Step05ActualRetainedFromRelevantWeak432
import Step05ActualFirstRegisteredCoarseCoefOwnerRadius432
import OriginalActualNativeSelectorCut851

/-! The actual first fine selector is retained on its annular row
once the true original physical nearby-small Pr source is bound.
The only raw distance candidates not automatic satisfy the original
log(2/t) threshold, transported by the actual compounded signed
physical parent map. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSelectedEnergyRoster851
  XuGap.ActualNativeSelectorCut851
noncomputable section
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)
(hNM:N.val=L*M.val)(h:ActualFirstSignedChannel432)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF"=>RegisteredFace(N*2).val
local notation "AnchorF"=>actualFirstRawSignedPhysicalOrientedAnchor432 N M L cutN cutF (cutN+1) h
variable (X:Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RegisteredBond M.val)
  (C:=RegisteredFace M.val)(K:=RegisteredFirstComplement N M))

theorem actualFirstOuterFineSelectorRetained432(r:ℝ)(p:RF)
    (hdf:X.df=registeredFaceDistance)(ht:0<X.t)(hsel:0<X.rsel)
    (hDelay:4*X.rsel*Real.log (2/X.t)≤r)
    (hSmall:∀q:RF,dist (AnchorF p) (AnchorF q)≤r→chord (X.fineGroup q)≤X.t):
    X.eval.mask p=true:=by
  change retained X.t X.rsel X.df (fun q=>chord (X.fineGroup q)) p=true
  apply actualRetainedFromRelevantWeak432 X.t X.rsel X.df _ p ht.le hsel
    (by intro q;rw [hdf];exact Nat.cast_nonneg _) (fun q=>actualCompactChordBound _)
  intro q hrel
  have hD: X.df p q<X.rsel*Real.log (2/X.t):=by
    have he:Real.exp (X.df p q/X.rsel)<2/X.t:=(lt_div_iff₀ ht).2 (by
      simpa [mul_comm] using hrel)
    have hlog:= (Real.lt_log_iff_exp_lt (div_pos (by norm_num:0<(2:ℝ)) ht)).2 he
    exact (by simpa [mul_comm] using (div_lt_iff₀ hsel).1 hlog)
  have hdist:=actualFirstRegisteredSignedSelectorDistance432 N M L cutF cutN hNM h p q
  change dist (AnchorF p) (AnchorF q)≤4*registeredFaceDistance p q at hdist
  rw [hdf] at hD
  exact hSmall q (hdist.trans (by linarith only [hD,hDelay]))
theorem actualFirstOuterCoarseSelectorRetained432
    (cutOut:Paper.Lattice M)(r:ℝ)(p:RegisteredFace M.val)
    (hdc:X.dc=registeredFaceDistance)(ht:0<X.tc)(hsel:0<X.rsel)
    (hDelay:X.rsel*Real.log (2/X.tc)≤r)
    (hSmall:∀q:RegisteredFace M.val,dist (actualOldSignedCoarseAnchor432 cutOut h p.1)
      (actualOldSignedCoarseAnchor432 cutOut h q.1)≤r→chord (X.coarseGroup q)≤X.tc):
    X.eval.maskc p=true:=by
  change retained X.tc X.rsel X.dc (fun q=>chord (X.coarseGroup q)) p=true
  apply actualRetainedFromRelevantWeak432 X.tc X.rsel X.dc _ p ht.le hsel
    (by intro q;rw [hdc];exact Nat.cast_nonneg _) (fun q=>actualCompactChordBound _)
  intro q hrel
  have hD:X.dc p q<X.rsel*Real.log (2/X.tc):=by
    have he:Real.exp (X.dc p q/X.rsel)<2/X.tc:=(lt_div_iff₀ ht).2 (by
      simpa [mul_comm] using hrel)
    have hlog:=(Real.lt_log_iff_exp_lt (div_pos (by norm_num:0<(2:ℝ)) ht)).2 he
    exact (by simpa [mul_comm] using (div_lt_iff₀ hsel).1 hlog)
  apply hSmall q
  unfold actualOldSignedCoarseAnchor432
  rw [actualOldSignedNativeCoordRead432 cutOut h,actualOldSignedNativeCoordRead432 cutOut h]
  change (XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
      (actualOldNativeSignedCoord432 h (toNativeSite p.1))
      (actualOldNativeSignedCoord432 h (toNativeSite q.1)):ℝ)≤r
  rw [actualOldNativeSignedDistEq432]
  rw [hdc] at hD
  change registeredFaceDistance q p≤r
  have heq:registeredFaceDistance q p=registeredFaceDistance p q:=by
    unfold registeredFaceDistance
    rw [XuGap.ActualNativeOwnerFineCount851.nativeSupSymm]
  rw [heq]
  exact hD.le.trans hDelay

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstOuterFineSelectorRetained432

#print axioms Step17Source.Occupied.HardTwo.actualFirstOuterCoarseSelectorRetained432
