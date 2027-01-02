import ActualPortBufferedOppositeLinearWord432
import ActualPortBufferedFineCrumbParity432
/-! Original arbitrary homogeneous Fine mark read in the same
physical selected AP coordinates. Literal flake/crumb expansion,
unsupported and wrong-parity coefficients are zero. At the actual
opposite plane the old reverseW equals the true target reversing
mirror of its canonical physical polynomial. No free phase. -/
namespace Paper
open YM YM.CF YM.CF.Pastry YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Rush YM.Lattice Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1400000
variable {m B:Side}
local notation "N" => CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
local notation "G" => actualPortGrass432 (Tx N (Fin 3))
theorem actualPortBufferedOppositeLinearSum432 {I:Type*}[Fintype I](X:Sheen m B)
    (w:I→List G)(c:I→ℂ)(b:Bool)
    (hb:∀i,c i≠0→decide ((w i).length%2=1)=b)
    (hw:∀i,c i≠0→∀O∈w i,O∈actualPortBufferedPastDegreeOne432 N)
    {θ:G→G}(h:actualPortTargetIsMirror432 θ):
    let d:Site N:=fun _=>(((N).val/2:ℕ):ZMod (N).val)
    Reed.reverseW (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N) b
      (actualPortBufferedPhysicalAntiReader432 X d (∑i,c i • (w i).prod))=
      actualPortBufferedPhysicalAntiReader432 X d (θ (∑i,c i • (w i).prod)):=by
  intro d
  have hrs (f:I→G):actualPortBufferedPhysicalAntiReader432 X d (∑i,f i)=
        ∑i,actualPortBufferedPhysicalAntiReader432 X d (f i):=by
    classical
    induction (Finset.univ:Finset I) using Finset.induction_on with
    | empty=>simp [actualPortBufferedPhysicalReaderZero432]
    | @insert i t hi ih =>rw [Finset.sum_insert hi,Finset.sum_insert hi,actualPortBufferedPhysicalReaderAdd432,ih]
  rw [hrs,actualPortTargetMirrorSum432 h,hrs]
  unfold Reed.reverseW
  rw [theta_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz:c i=0
  · simp [hz,actualPortBufferedPhysicalReaderZero432,actualPortTargetMirrorZero432 h,theta_zero]
  · rw [h.smul,actualPortBufferedPhysicalReaderSmul432,actualPortBufferedPhysicalReaderSmul432,theta_smul,star_star,smul_comm]
    have hh:=actualPortBufferedOppositeLinearWord432 X (w i) (hw i hz) h
    dsimp only at hh
    rw [hb i hz] at hh
    exact congrArg (fun v=>c i • v) hh
theorem actualPortBufferedOppositeFine432(X:Sheen m B)(A:FC (Single N))
    {S:Finset (Single N)}{b:Bool}(hA:Fine (Tset N) S b A)
    (hS:∀i∈S,(i.1.1 3).valMinAbs<0)
    {θ:G→G}(h:actualPortTargetIsMirror432 θ):
    let d:Site N:=fun _=>(((N).val/2:ℕ):ZMod (N).val)
    Reed.reverseW (prepU (plane 3 ((N).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert N) b A=
      actualPortBufferedPhysicalAntiReader432 X d (θ (actualPortBufferedPhysicalFineSigma432 X d A)):=by
  intro d
  let J:=postC X*cutM (Tset N)ᶜ
  let E:=ExteriorAlgebra.map ((actualPortSeamUnitary432 N (Fin 3) d).valᵀ).toLin'
  let F:=fun i=>E (actualPortOriginalToPhysicalSigma432 N (actualPortBufferedDriftSigma432 (Tset N)ᶜ J i))
  let w:=fun t:Finset (Single N)=>(t.sort (·≤·)).map F
  let c:=fun t:Finset (Single N)=>star (crumb (twist (star (flake (Tset N)ᶜ)) A) t)
  have hA':Absorb S (twist (star (flake (Tset N)ᶜ)) A):=YM.CF.Buffered.Advance.sub_plain hA
  have hpoly:actualPortBufferedPhysicalFineSigma432 X d A=∑t,c t • (w t).prod:=by
    unfold actualPortBufferedPhysicalFineSigma432 actualPortBufferedOriginalFineSigma432 actualPortBufferedSigmaExtract432
    simp only [actualPortOriginalToPhysicalSigmaSum432,map_sum,actualPortOriginalToPhysicalSigmaSmul432,map_smul]
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    change E (actualPortOriginalToPhysicalSigma432 N (((t.sort (·≤·)).map (actualPortBufferedDriftSigma432 (Tset N)ᶜ J)).prod))=(w t).prod
    unfold w
    generalize t.sort (·≤·)=v
    induction v with
    | nil=>simp [actualPortOriginalToPhysicalSigma432,E]
    | cons i v ih =>
      rw [List.map_cons,List.prod_cons,actualPortOriginalToPhysicalSigmaMul432,map_mul,ih,List.map_cons,List.prod_cons]
  have hR:=actualPortBufferedPhysicalReaderReentry432 X d A hA
  rw [hpoly] at hR ⊢
  conv_lhs => rw [←hR]
  refine actualPortBufferedOppositeLinearSum432 X w c b ?_ ?_ h
  · intro t ht
    by_contra! hf
    have hc:=actualPortBufferedFineCrumbParity432 (Tset N) S hA t
        (by simpa [w,List.length_map] using hf)
    exact ht (by simp [c,hc])
  · intro t ht O hO
    have htS:t⊆S:=by
      by_contra h
      exact ht (actualPortBufferedSigmaExtractUnsupported432 (Tset N)ᶜ S A hA' t h)
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hO
    exact actualPortBufferedPhysicalDriftDegreeOne432 X d i (hS i (htS ((Finset.mem_sort _).mp hi)))
end
end Paper
#print axioms Paper.actualPortBufferedOppositeLinearSum432
#print axioms Paper.actualPortBufferedOppositeFine432
