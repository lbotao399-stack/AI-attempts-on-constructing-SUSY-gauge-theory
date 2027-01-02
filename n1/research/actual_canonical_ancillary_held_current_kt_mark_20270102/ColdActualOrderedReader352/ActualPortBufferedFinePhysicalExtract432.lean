import ActualPortPhysicalReflectedCoeffMap432
import ActualPortBufferedFineSigmaExtract432
import ActualPortPhysicalReflectedSigmaCoefficients432
import ActualPortOriginalPhysicalSigmaLeftInverse432
import ActualPortTargetRawPastWord432
import ActualPortSeamBerezin432
/-! Canonical actual original Fine mark back to native physical
exterior polynomial, no independent representation or arbitrary support
selector. Literal lower J and physical Majorana inverse preserve
site support; actual AP seam diagonal preserves it again. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Buffered Matrix Finset
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
def actualPortBufferedOriginalFineSigma432(X:Sheen m B)(A:FC (Single (CSide m B))) :=
  actualPortBufferedSigmaExtract432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ) A
def actualPortBufferedPhysicalFineSigma432(X:Sheen m B)(d:Site (CSide m B))(A:FC (Single (CSide m B))):=
  ExteriorAlgebra.map ((actualPortSeamUnitary432 (CSide m B) (Fin 3) d).valᵀ).toLin'
    (actualPortOriginalToPhysicalSigma432 (CSide m B) (actualPortBufferedOriginalFineSigma432 X A))

theorem actualPortBufferedOriginalFineSigmaRead432(X:Sheen m B)(A:FC (Single (CSide m B)))
    {S:Finset (Single (CSide m B))}{b:Bool}(hA:Fine (Tset (CSide m B)) S b A):
    actualPortOriginalAntiReader432 X (actualPortBufferedOriginalFineSigma432 X A)=A:=by
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let C:=postC X
  have hc:Cᵀ= -C:=starC (hook X∘node) (fun i=>hookN X (node i))
  have hCr:cc C=C:=actualPortPostCReal432 N X
  have hU:C*star C=1:=(LxxX X).2
  have hB:Commute (cutM sᶜ) C:=by unfold s;rw [compl_compl];exact stoneQ X
  obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hc hCr hU (actualPortMarkedComplementCommute432 s C hB)
  have hJr:cc (C*cutM s)=C*cutM s:=by rw [cc_mul,hCr,cut_real]
  unfold actualPortOriginalAntiReader432 actualPortBufferedOriginalFineSigma432
  have hr:Plain (twist (star (flake s)) A):=(YM.CF.Buffered.Advance.sub_plain hA).packs (subset_univ _)
  exact actualPortBufferedSigmaExtractRead432 s (C*cutM s) (actualPortOriginalMarkedRightSupport432 X) hJr hSq A hr

theorem actualPortBufferedPhysicalSigmaGenPast432 (d:Site (CSide m B))(i:Single (CSide m B))
    (hi:(i.1.1 3).valMinAbs<0):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 (CSide m B) (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 (CSide m B) (actualPortGrassGen432 i))∈
        actualPortTargetPastGrass432 (CSide m B):=by
  rw [actualPortOriginalSigmaInverseGen432,map_sum]
  apply Subalgebra.sum_mem
  intro p hp
  by_cases h:p.1=i.1.1
  · rcases p with ⟨x,c,a⟩
    have he:x=i.1.1:=h
    have hx:(x 3).valMinAbs<0:=by rw [he];exact hi
    rw [map_smul,actualPortSeamGenerator432]
    exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (actualPortTargetRawPastGenerator432 x hx c a) _) _
  · rw [actualPortOriginalSigmaInverseCoeffLocal432 _ _ _ h,zero_smul,map_zero]
    exact Subalgebra.zero_mem _
theorem actualPortBufferedPhysicalDriftPast432(X:Sheen m B)(d:Site (CSide m B))(i:Single (CSide m B))
    (hi:(i.1.1 3).valMinAbs<0):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 (CSide m B) (Fin 3) d).valᵀ).toLin'
      (actualPortOriginalToPhysicalSigma432 (CSide m B)
        (actualPortBufferedDriftSigma432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ) i))∈
      actualPortTargetPastGrass432 (CSide m B):=by
  unfold actualPortBufferedDriftSigma432
  split
  · simp only [actualPortOriginalToPhysicalSigmaSum432,map_sum,actualPortOriginalToPhysicalSigmaSmul432,map_smul]
    apply Subalgebra.sum_mem
    intro q hq
    by_cases hs:q.1.1=i.1.1
    · exact Subalgebra.smul_mem _ (actualPortBufferedPhysicalSigmaGenPast432 d q (hs.symm ▸ hi)) _
    · rw [actualPortOriginalJLocal432 X i q (Ne.symm hs),zero_smul]
      exact Subalgebra.zero_mem _
  · exact actualPortBufferedPhysicalSigmaGenPast432 d i hi

theorem actualPortBufferedPhysicalFineSigmaPast432(X:Sheen m B)(d:Site (CSide m B))(A:FC (Single (CSide m B)))
    {S:Finset (Single (CSide m B))}{b:Bool}(hA:Fine (Tset (CSide m B)) S b A)
    (hS:∀i∈S,(i.1.1 3).valMinAbs<0):
    actualPortBufferedPhysicalFineSigma432 X d A∈actualPortTargetPastGrass432 (CSide m B):=by
  let N:=CSide m B
  let f:=ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
  let G:=postC X*cutM (Tset N)ᶜ
  let J:=actualPortBufferedDriftSigma432 (Tset N)ᶜ G
  have hA':Absorb S (twist (star (flake (Tset N)ᶜ)) A):=YM.CF.Buffered.Advance.sub_plain hA
  unfold actualPortBufferedPhysicalFineSigma432 actualPortBufferedOriginalFineSigma432 actualPortBufferedSigmaExtract432
  simp only [actualPortOriginalToPhysicalSigmaSum432,map_sum,actualPortOriginalToPhysicalSigmaSmul432,map_smul]
  apply Subalgebra.sum_mem
  intro t ht
  by_cases hu:t⊆S
  · apply Subalgebra.smul_mem
    have he:∀i∈t.sort (·≤·),(i.1.1 3).valMinAbs<0:=by intro i hi;exact hS i (hu ((Finset.mem_sort _).mp hi))
    change f (actualPortOriginalToPhysicalSigma432 N (((t.sort (·≤·)).map J).prod))∈_
    generalize ht':t.sort (·≤·)=w at he ⊢
    clear ht'
    induction w with
    | nil=>simpa [actualPortOriginalToPhysicalSigma432,f] using (actualPortTargetPastGrass432 N).one_mem
    | cons i w ih=>
      rw [List.map_cons,List.prod_cons,actualPortOriginalToPhysicalSigmaMul432,map_mul]
      exact Subalgebra.mul_mem _ (actualPortBufferedPhysicalDriftPast432 X d i (he i (by simp))) (ih (fun i hi=>he i (by simp [hi])))
  · rw [actualPortBufferedSigmaExtractUnsupported432 _ _ A hA' t hu,zero_smul]
    exact Subalgebra.zero_mem _
end
end Paper
#print axioms Paper.actualPortBufferedOriginalFineSigmaRead432
#print axioms Paper.actualPortBufferedPhysicalSigmaGenPast432
#print axioms Paper.actualPortBufferedPhysicalDriftPast432
#print axioms Paper.actualPortBufferedPhysicalFineSigmaPast432
