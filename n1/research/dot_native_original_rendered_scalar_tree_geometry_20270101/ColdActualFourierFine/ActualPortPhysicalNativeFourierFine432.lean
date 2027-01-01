import ActualPortOriginalBareSigmaBasis432
import ActualPortNativeAntiGenerator432
import YM.CF.Reed.Dance
/-! Genuine original Reed.Fine support of the actual native Fourier
CAR generator: upper put, lower same-site linear combination of takes.
The original upper Tset and actual postC site-locality pay the support,
not a freely supplied transpose or gauge callback. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Reed Matrix Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortNativeFourierFine432(X:Sheen m B)(i:Single (CSide m B))(t:Finset (Single (CSide m B)))
    (ht : ∀ r : Single (CSide m B), r.1.1 = i.1.1 → r ∈ t):
    Fine (Tset (CSide m B)) t true
      (actualPortNativeFourierOp432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ) i):=by
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let J:=postC X*cutM s
  change Fine (Tset N) t true (actualPortNativeFourierOp432 s J i)
  unfold actualPortNativeFourierOp432
  by_cases hi:i∈s
  · rw [if_pos hi]
    have hsum:Fine (Tset N) t true (∑r,J i r•takeF r):=by
      apply Fine.sumF
      intro r hr
      by_cases hrs:r∈s
      · by_cases hloc:r.1.1=i.1.1
        · have hnot:r∉Tset N:=mem_compl.mp hrs
          have hseed:Fine (Tset N) t true (-takeF r):=by
            have h0:=Fine.seed (s:=Tset N) (t:=t) r (ht r hloc)
            change Fine (Tset N) t true (if r∈Tset N then put r else -takeF r) at h0
            rw [if_neg hnot] at h0
            exact h0
          have htake:Fine (Tset N) t true (takeF r):=by simpa using hseed.scale (-1)
          exact htake.scale _
        · have hz:J i r=0:=actualPortOriginalJLocal432 X i r (Ne.symm hloc)
          rw [hz,zero_smul]
          exact Fine.empty _
      · have hz:J i r=0:=actualPortOriginalMarkedRightSupport432 X i r hrs
        rw [hz,zero_smul]
        exact Fine.empty _
    simpa using hsum.scale (-1)
  · rw [if_neg hi]
    have hup:i∈Tset N:=not_not.mp (show ¬i∉Tset N from fun h=>hi (mem_compl.mpr h))
    have hseed:=Fine.seed (s:=Tset N) (t:=t) i (ht i rfl)
    change Fine (Tset N) t true (if i∈Tset N then put i else -takeF i) at hseed
    rw [if_pos hup] at hseed
    exact hseed
end
end Paper
#print axioms Paper.actualPortNativeFourierFine432
