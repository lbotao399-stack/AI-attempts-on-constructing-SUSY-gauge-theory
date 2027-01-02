import ActualOldOrdinaryGramProjectionLocalSeam432
import ActualOldOrdinaryGramProjectionCommonStrip432
import ActualOldOrdinaryComplexCoverDecay432
/-! Original regular sign-band symbol 2P−I and its literal
continuous Fourier coefficient, on both actual incoming/outgoing
variable histories, including bare. Common fixed-J rate and cap
before all periods. No fitted band coefficient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
def actualOldOrdinaryHistorySignLiteral432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  (2:ℂ)•actualOldOrdinaryVariableSpinProjectionLiteral432 steps p-1
def actualOldOrdinaryHistorySignFourier432(steps:List ActualOrdinaryHistoryStep)(d:LiftVector)(i j:Fin 4):ℂ:=
  actualPhysicalScalarComplexCoeff432 (fun p=>actualOldOrdinaryHistorySignLiteral432 steps (actualHistoryRealEmbed432 p) i j) d
theorem actualOldOrdinaryHistorySignFourierUniform432(J:ℕ):
  ∃η B:ℝ,0<η ∧ 0<B ∧ ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀d:LiftVector,∀i j:Fin 4,
      ‖actualOldOrdinaryHistorySignFourier432 tail d i j‖≤B*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)) ∧
      ‖actualOldOrdinaryHistorySignFourier432 (s::tail) d i j‖≤B*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  obtain ⟨w,B,hw,hwπ,hB,hP⟩:=actualOldOrdinaryGramProjectionCommonStrip432 J
  obtain ⟨η1,hη1,hS1⟩:=actualOldOrdinaryGramProjectionLocalSeam432 J
  obtain ⟨η2,hη2,hS2⟩:=actualOldOrdinaryGramProjectionLocalSeam432 (J+1)
  let η:=min w (min η1 η2)
  have hη:0<η:=lt_min hw (lt_min hη1 hη2)
  have hηw:η≤w:=min_le_left _ _
  have hη1':η≤η1:=(min_le_right _ _).trans (min_le_left _ _)
  have hη2':η≤η2:=(min_le_right _ _).trans (min_le_right _ _)
  have hsub(v:ℝ)(hv:η≤v):actualHistoryComplexBox432 η⊆actualHistoryComplexBox432 v:=fun p hp i=>⟨(hp i).1.trans_le (by linarith),(hp i).2.trans_le hv⟩
  refine ⟨η/2,2*B+1,by positivity,by positivity,?_⟩
  intro s tail hJ hAd hm hodd d i j
  let G:=fun steps=>fun p:HistMomentum=>actualOldOrdinaryHistorySignLiteral432 steps p i j
  have hprice(steps:List ActualOrdinaryHistoryStep)
      (hA:DifferentiableOn ℂ (fun p=>actualOldOrdinaryVariableSpinProjectionLiteral432 steps p i j) (actualHistoryComplexBox432 w))
      (hC:∀p∈actualHistoryComplexBox432 w,‖actualOldOrdinaryVariableSpinProjectionLiteral432 steps p i j‖≤B)
      (hS:∀p axis,p∈actualHistoryComplexBox432 η→actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 η→
        actualOldOrdinaryVariableSpinProjectionLiteral432 steps (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
          actualOldOrdinaryVariableSpinProjectionLiteral432 steps p):
      ‖actualOldOrdinaryHistorySignFourier432 steps d i j‖≤(2*B+1)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
    have hAn:DifferentiableOn ℂ (G steps) (actualHistoryComplexBox432 η):=by
      change DifferentiableOn ℂ (fun p=>(2:ℂ)*actualOldOrdinaryVariableSpinProjectionLiteral432 steps p i j-(1:Matrix (Fin 4) (Fin 4) ℂ) i j) _
      exact ((differentiableOn_const (2:ℂ)).mul (hA.mono (hsub w hηw))).sub (differentiableOn_const _)
    have hCap(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 η):‖G steps p‖≤2*B+1:=by
      change ‖(2:ℂ)*actualOldOrdinaryVariableSpinProjectionLiteral432 steps p i j-(1:Matrix (Fin 4) (Fin 4) ℂ) i j‖≤_
      calc
        _≤‖(2:ℂ)*actualOldOrdinaryVariableSpinProjectionLiteral432 steps p i j‖+‖(1:Matrix (Fin 4) (Fin 4) ℂ) i j‖:=norm_sub_le _ _
        _≤_:=by rw [norm_mul,show ‖(2:ℂ)‖=2 by norm_num];linarith [hC p (hsub w hηw hp),actualOldOrdinaryOneEntryCap432 i j]
    have hSeam:ActualPhysicalScalarLocalSeam432 (G steps) η:=by
      intro p axis hp hp'
      change actualOldOrdinaryHistorySignLiteral432 steps (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i j=
        actualOldOrdinaryHistorySignLiteral432 steps p i j
      unfold actualOldOrdinaryHistorySignLiteral432
      rw [hS p axis hp hp']
    exact actualOldOrdinaryComplexCoverDecay432 (G steps) (η/2) η (2*B+1)
      (by positivity) (by linarith) (by positivity) hAn hSeam hCap d
  obtain ⟨⟨hA1,hC1⟩,hAt,hCt⟩:=hP s tail hJ hAd hm hodd i j
  constructor
  · apply hprice tail hAt hCt
    intro p axis hp hp'
    cases tail with
    | nil=>exact actualOldOrdinaryGramBareProjectionSeam432 p axis
    | cons t ts=>
      obtain ⟨_,_,hJ0,hJu,hJv,hAdt⟩:=hAd
      have hmt:1≤t.J-1:=by omega
      have hot:∀a∈t::ts,a.L%2=1:=fun a ha=>hodd a (List.mem_cons_of_mem s ha)
      rcases (show t.J=J∨t.J=J+1 by omega) with ht|ht
      · exact hS1 t ts ht hAdt hmt hot p axis (hsub η1 hη1' hp) (hsub η1 hη1' hp')
      · exact hS2 t ts ht hAdt hmt hot p axis (hsub η2 hη2' hp) (hsub η2 hη2' hp')
  · apply hprice (s::tail) hA1 hC1
    intro p axis hp hp'
    exact hS1 s tail hJ hAd hm hodd p axis (hsub η1 hη1' hp) (hsub η1 hη1' hp')
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryHistorySignFourierUniform432
