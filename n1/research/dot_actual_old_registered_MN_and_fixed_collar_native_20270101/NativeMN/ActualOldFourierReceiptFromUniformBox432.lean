import ActualOldUncutPhysicalMNWaveActionCoreUnified432
import ActualOldScalarCoverRebind432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set
open scoped Matrix
theorem actualOldFourierReceiptFromUniformBox432 {I K:Type}
    (F:HistMomentum→Matrix I K ℂ)(w C:ℝ)(hw:0<w)(hC:0≤C)
    (hA:∀i j,DifferentiableOn ℂ (fun p=>F p i j) (actualHistoryComplexBox432 w))
    (hS:∀i j,ActualPhysicalScalarLocalSeam432 (fun p=>F p i j) w)
    (hB:∀p∈actualHistoryComplexBox432 w,∀i j,‖F p i j‖≤C)
    (hR:∀p:HistMomentum,(∀i,(p i).im=0∧|(p i).re|≤Real.pi)→
      ∀i j,F (-p) i j=star (F p i j)):
    ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum F):=by
  let E:=fun (p:Momentum)=>(fun i=>(p i:ℂ):HistMomentum)
  have hE:Continuous E:=by unfold E;fun_prop
  have hmem:∀p∈physicalMomentumBox,E p∈actualHistoryComplexBox432 w:=by
    intro p hp i
    exact ⟨by change |p i|<Real.pi+w;have h:=abs_le.mpr (hp i);linarith,by simp [E,hw]⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact (hA i j).continuousOn.comp hE.continuousOn hmem
  · intro i j p q hp hq a hrest ha
    have he:E q=actualHistoryMomentumTranslate432 (E p) (Pi.single a 1):=by
      funext k
      by_cases hk:k=a
      · subst k
        simp [E,ha,actualHistoryMomentumTranslate432,Complex.ofReal_add,Complex.ofReal_mul]
      · simp [E,hrest k hk,actualHistoryMomentumTranslate432,Pi.single_eq_of_ne hk]
    change F (E q) i j=F (E p) i j
    rw [he]
    exact hS i j _ a (hmem p hp) (he ▸ hmem q hq)
  · intro i j p hp
    change F (E (-p)) i j=star (F (E p) i j)
    rw [show E (-p)=-E p by funext a;simp [E]]
    exact hR (E p) (fun a=>⟨by simp [E],by simpa [E] using abs_le.mpr (hp a)⟩) i j
  · intro i j
    unfold actualPhysicalFourierCoefficient restrictActualRealMomentum
    exact actualPhysicalScalarCoverAbsFromBox432 (fun p=>F p i j) (w/2) w C
      (by positivity) (by linarith) hC (hA i j) (hS i j) (fun p hp=>hB p hp i j)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFourierReceiptFromUniformBox432
