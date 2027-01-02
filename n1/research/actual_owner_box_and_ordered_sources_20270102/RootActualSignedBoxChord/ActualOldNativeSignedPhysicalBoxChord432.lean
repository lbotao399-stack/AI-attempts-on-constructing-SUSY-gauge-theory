import ActualOldNativeSignedPhysicalBoxMass432
import ActualOldNativeSignedNoiseRelativeChordCore432
import ActualOldNativeAffineSignedFaceEquiv432

/-! The original literal unsigned physical Box chord inequality
transfers to the exact signed pullback. The predictor input Q is the
same physical Q, transported as a link field, not evaluated again. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {N M:ℕ+}
local instance rootBoxChordN : NeZero N.val:=⟨N.ne_zero⟩
local instance rootBoxChordM : NeZero M.val:=⟨M.ne_zero⟩
local notation "F"=>RegisteredFace N.val
local notation "C"=>RegisteredFace M.val
local notation "B"=>RegisteredBond M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "cF"=> (fun (U:Config N.val) (p:F)=>chord (plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)))
local notation "cC"=> (fun (V:Config M.val) (q:C)=>chord (plaquetteGroup V q.1 (orderedFaceAxis q.2 0) (orderedFaceAxis q.2 1)))
local notation "cN"=> (fun (V Q:Config M.val) (b:B)=>chord (V b*(Q b)⁻¹))

theorem actualOldNativeSignedBoxFineChordSum432(L R:ℕ)(k:ℝ)(h:H)(U:Config N.val)(q:C):
    ∑p∈actualOldNativeSignedFineBox432 (N:=N) L R h q,k*cF (actualOldNativeAffineSignedField432 U h) p=
    ∑p∈actualOldNativeRegisteredFineBox432 (N:=N) L R (actualOldNativeAffineRegisteredFaceEquiv432 h q),k*cF U p:=by
  classical
  unfold actualOldNativeSignedFineBox432
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro p _
  have he:=actualOldNativeAffineRegisteredFaceChord432 h U ((actualOldNativeAffineRegisteredFaceEquiv432 (n:=N.val) h).symm p)
  change cF (actualOldNativeAffineSignedField432 U h) ((actualOldNativeAffineRegisteredFaceEquiv432 (n:=N.val) h).symm p)=
    cF U (actualOldNativeAffineRegisteredFaceEquiv432 h ((actualOldNativeAffineRegisteredFaceEquiv432 (n:=N.val) h).symm p)) at he
  rw [Equiv.apply_symm_apply] at he
  exact congrArg (fun x:ℝ=>k*x) he

theorem actualOldNativeSignedBoxNoiseChordSum432(h:H)(V Q:Config M.val)(q:C):
    ∑b∈actualOldNativeSignedNoiseBox432 h q,cN (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Q h) b=
    ∑b∈actualOldNativeCoarseBoundarySet432 (actualOldNativeAffineRegisteredFaceEquiv432 h q),cN V Q b:=by
  classical
  unfold actualOldNativeSignedNoiseBox432
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro b _
  have he:=actualOldNativeSignedNoiseRelativeChord432 V Q h ((actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h).symm b)
  change cN (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Q h) ((actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h).symm b)=
    cN V Q (actualOldNativeAffineSignedStoredEquiv432 h ((actualOldNativeAffineSignedStoredEquiv432 (n:=M.val) h).symm b)) at he
  rw [Equiv.apply_symm_apply] at he
  exact he

theorem actualOldNativeSignedBoxChordBound432(L R:ℕ)(k:ℝ)(h:H)(U:Config N.val)(V Q:Config M.val)(q:C)
    (hBox:cC V (actualOldNativeAffineRegisteredFaceEquiv432 h q)≤
      (∑p∈actualOldNativeRegisteredFineBox432 (N:=N) L R (actualOldNativeAffineRegisteredFaceEquiv432 h q),k*cF U p)+
      ∑b∈actualOldNativeCoarseBoundarySet432 (actualOldNativeAffineRegisteredFaceEquiv432 h q),cN V Q b):
    cC (actualOldNativeAffineSignedField432 V h) q≤
      (∑p∈actualOldNativeSignedFineBox432 (N:=N) L R h q,k*cF (actualOldNativeAffineSignedField432 U h) p)+
      ∑b∈actualOldNativeSignedNoiseBox432 h q,cN (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Q h) b:=by
  have hc:=actualOldNativeAffineRegisteredFaceChord432 h V q
  change cC (actualOldNativeAffineSignedField432 V h) q=cC V (actualOldNativeAffineRegisteredFaceEquiv432 h q) at hc
  rw [hc,actualOldNativeSignedBoxFineChordSum432,actualOldNativeSignedBoxNoiseChordSum432]
  exact hBox
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedBoxFineChordSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedBoxNoiseChordSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedBoxChordBound432
