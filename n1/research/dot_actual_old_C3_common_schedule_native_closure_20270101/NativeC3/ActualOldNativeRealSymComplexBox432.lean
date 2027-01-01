import ActualOldNativeConjNegDifferentiableAt432
import ActualOldNativeFourAxisDifferentiableIdentity432

/-! Extend actual ordinary real symmetry of a physical entry
from its real section to the same complex thin box. Both
conjugations are applied together; real reflection alone is not
a holomorphic map. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set

theorem actualOldNativeConjNegBox432(w:ℝ)(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):
    (fun i=>-star (p i))∈actualHistoryComplexBox432 w:=by
  intro i
  simpa [Complex.neg_re,Complex.neg_im,Complex.star_def,Complex.conj_re,Complex.conj_im,abs_neg] using hp i

theorem actualOldNativeRealSymComplexBox432(f:HistMomentum→ℂ)(w:ℝ)(hw:0<w)
    (hD:∀p∈actualHistoryComplexBox432 w,DifferentiableAt ℂ f p)
    (hReal:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→star (f (-p))=f p):
    ∀p∈actualHistoryComplexBox432 w,star (f (fun i=>-star (p i)))=f p:=by
  let a:Fin 4→ℝ:=fun _=>-(Real.pi+w)
  let b:Fin 4→ℝ:=fun _=>Real.pi+w
  let g:=fun p:HistMomentum=>star (f (fun i=>-star (p i)))
  have hab:∀i,a i<b i:=by intro i;dsimp [a,b];linarith [Real.pi_pos]
  have hBox:actualHistoryComplexBox432 w=actualHistoryOpenRectBox432 a b w:=by
    ext p
    simp only [actualHistoryComplexBox432,actualHistoryOpenRectBox432,actualHistoryComplexRectangle432,
      Set.mem_setOf_eq,a,b,abs_lt]
    exact ⟨fun h i=>⟨(h i).1.1,(h i).1.2,(h i).2.1,(h i).2.2⟩,
      fun h i=>⟨⟨(h i).1,(h i).2.1⟩,⟨(h i).2.2.1,(h i).2.2.2⟩⟩⟩
  have hG:∀p∈actualHistoryOpenRectBox432 a b w,DifferentiableAt ℂ g p:=by
    intro p hp
    exact actualOldNativeConjNegDifferentiableAt432 f p
      (hD _ (actualOldNativeConjNegBox432 w p (hBox.symm ▸ hp)))
  have hR:∀p∈actualHistoryOpenRectBox432 a b w,(∀i,(p i).im=0)→g p=f p:=by
    intro p hp hr
    have h: (fun i=>-star (p i))= -p:=by
      funext i
      congr 1
      apply Complex.ext <;> simp [Complex.star_def,hr i]
    unfold g
    rw [h]
    exact hReal p (hBox.symm ▸ hp) hr
  intro p hp
  exact actualOldNativeFourAxisDifferentiableIdentity432 g f a b w hab hw hG
    (fun q hq=>hD q (hBox.symm ▸ hq)) hR (hBox ▸ hp)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRealSymComplexBox432
