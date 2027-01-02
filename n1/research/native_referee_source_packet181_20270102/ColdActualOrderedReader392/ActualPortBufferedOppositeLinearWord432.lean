import ActualPortBufferedOppositeDegreeOne432
/-! Actual arbitrary linear combinations of strict-past physical
generators remain degree one under target mirror. Thus original
opposite-plane whole chord cancels actual reversal on ordered
words in such linear combinations, not only coordinate words. -/
namespace Paper
open YM YM.CF YM.CF.Buffered YM.CF.Scroll YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Rush YM.Lattice Matrix Finset Complex
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1100000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
local notation "G" => actualPortGrass432 (Tx N (Fin 3))
theorem actualPortBufferedMirrorDegreeOneRange432 {θ:G→G}(h:actualPortTargetIsMirror432 θ)
    (O:G)(hO:O∈actualPortBufferedPastDegreeOne432 N):
    θ O∈LinearMap.range (ExteriorAlgebra.ι ℂ : (Tx N (Fin 3)→ℂ) →ₗ[ℂ] G):=by
  induction hO using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i,hi,rfl⟩
    exact ⟨actualPortTargetMirrorVector432 i,(actualPortTargetMirrorVectorGen432 h i).symm⟩
  | zero=>rw [actualPortTargetMirrorZero432 h];exact Submodule.zero_mem _
  | add O Q hO hQ ihO ihQ =>rw [h.add];exact Submodule.add_mem _ ihO ihQ
  | smul c O hO ih =>rw [h.smul];exact Submodule.smul_mem _ _ ih
theorem actualPortBufferedMirrorLinearWordPhase432 {θ:G→G}(h:actualPortTargetIsMirror432 θ)
    (w:List G)(hw:∀O∈w,O∈actualPortBufferedPastDegreeOne432 N):
    θ w.prod=actualPortExteriorReverseSign432 w.length • (w.map θ).prod:=by
  let V:G→(Tx N (Fin 3)→ℂ):=fun O=>
    if hO:O∈actualPortBufferedPastDegreeOne432 N then
      Classical.choose (actualPortBufferedMirrorDegreeOneRange432 h O hO) else 0
  have hV:∀O∈w,ExteriorAlgebra.ι ℂ (V O)=θ O:=by
    intro O hO
    simp only [V,dif_pos (hw O hO)]
    exact Classical.choose_spec (actualPortBufferedMirrorDegreeOneRange432 h O (hw O hO))
  have hr:θ w.prod=(w.reverse.map θ).prod:=by
    clear hV hw V
    induction w with
    | nil=>simp [h.one]
    | cons O w ih =>
      rw [List.prod_cons,h.mul,ih,List.reverse_cons,List.map_append,List.prod_append]
      simp
  rw [hr]
  have hm:w.map θ=(w.map V).map (ExteriorAlgebra.ι ℂ):=by
    rw [List.map_map]
    apply List.map_congr_left
    intro O hO
    exact (hV O hO).symm
  rw [List.map_reverse,hm]
  have he:=actualPortExteriorReverse432 (w.map V)
  simpa only [actualPortExteriorWord432,List.length_map,List.map_reverse] using he

variable {m B:Side}
local notation "P" => CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))][LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
theorem actualPortBufferedOppositeLinearWord432(X:Sheen m B)
    (w:List (actualPortGrass432 (Tx P (Fin 3))))
    (hw:∀O∈w,O∈actualPortBufferedPastDegreeOne432 P)
    {θ:actualPortGrass432 (Tx P (Fin 3))→actualPortGrass432 (Tx P (Fin 3))}
    (h:actualPortTargetIsMirror432 θ):
    let d:Site P:=fun _=>(((P).val/2:ℕ):ZMod (P).val)
    Reed.reverseW (prepU (plane 3 ((P).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert P)
      (decide (w.length%2=1)) (actualPortBufferedPhysicalAntiReader432 X d w.prod)=
      actualPortBufferedPhysicalAntiReader432 X d (θ w.prod):=by
  intro d
  have hc (v:List (actualPortGrass432 (Tx P (Fin 3)))) (hv:∀O∈v,O∈actualPortBufferedPastDegreeOne432 P):
      theta (prepU (plane 3 ((P).val:ℤ)) (YM.CF.Fixed.pinSpin 3) inert P)
       (actualPortBufferedPhysicalAntiReader432 X d v.prod)=
       actualPortBufferedPhysicalAntiReader432 X d ((v.map fun O=>Complex.I • θ O).prod):=by
    induction v with
    | nil=>simp only [List.map_nil,List.prod_nil,actualPortBufferedPhysicalReaderOne432,theta_one]
    | cons O v ih =>
      simp only [List.map_cons,List.prod_cons,actualPortBufferedPhysicalReaderMul432,theta_mul]
      rw [ih (by intro Q hQ;exact hv Q (List.mem_cons_of_mem O hQ)),
        actualPortBufferedOppositeDegreeOne432 X h O (hv O (List.mem_cons_self ..)),
        actualPortBufferedPhysicalReaderSmul432,show star (Complex.I:ℂ)= -Complex.I from Complex.conj_I]
  have hprod (v:List (actualPortGrass432 (Tx P (Fin 3)))):
      (v.map fun O=>Complex.I • θ O).prod=Complex.I^v.length • (v.map θ).prod:=by
    induction v with
    | nil=>simp
    | cons O v ih =>
      simp only [List.map_cons,List.prod_cons,List.length_cons,ih,smul_mul_smul_comm,pow_succ]
      rw [mul_comm]
  unfold Reed.reverseW
  rw [hc w hw,←star_star (Reflect.chord (decide (w.length%2=1))),←actualPortBufferedPhysicalReaderSmul432]
  change actualPortBufferedPhysicalAntiReader432 X d
      (actualPortReflectDegreeChord432 w.length • (w.map fun O=>Complex.I • θ O).prod)=_
  rw [hprod,smul_smul,actualPortReflectDegreePhase432,actualPortBufferedMirrorLinearWordPhase432 h w hw]
end
end Paper
#print axioms Paper.actualPortBufferedMirrorDegreeOneRange432
#print axioms Paper.actualPortBufferedMirrorLinearWordPhase432
#print axioms Paper.actualPortBufferedOppositeLinearWord432
