import ActualOldNativeLiteralT0AffectedBeforeL432
import ActualOldNativeScheduledLiteralHistoryPrefix432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000

/-- Common original affected fine/noise choices for every literal
admitted chronological cut with bounded initial filter order and a
true fixed upper bound on that actual step's κ. Choose L first and W
second, independent of history depth or period. -/
theorem actualOldNativeLiteralT0AffectedCommonHistoryChoice432
    (Jmax:ℕ)(κmin κmax D δQ bf:ℝ)
    (hmin:0<κmin)(hD:0≤D)(hbf:0<bf)(hQ:0<δQ)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D):
    ∃L0:ℝ,1≤L0∧∀L:ℕ,L0≤(L:ℝ)→∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→
      ∀Jstart:ℕ,Jstart≤Jmax→∀pre post:List ActualOrdinaryHistoryStep,∀step:ActualOrdinaryHistoryStep,
        ActualHistOrdinaryAppendAdmitted432 Jstart (pre++step::post)→step.L=L→step.κ≤κmax→
        let J:=actualHistCurrentJ432 Jstart pre
        let K:=step.J
        let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
        let η:=actualOldNativeScheduledFiveRate432 J K κmin D
        let Kf:=actualOldNativeScheduledMfCap432 J K κmin D
        let Kn:=actualOldNativeScheduledMnCap432 J K κmin D
        let Ke:=actualOldHistUniformEllCap432 J κmin row
        let Kec:=actualOldHistUniformEllCap432 K κmin (actualOldNativeScheduledOutEllRow432 J K κmin D)
        let Ggeo:=actualOldNativeLiftGeom432 η
        let Hgeo:=actualOldNativeLiftGeom432 (η/2)
        let Ecap:=3*(Fintype.card HistTwo:ℝ)*Ke*Ggeo
        let ECcap:=3*(Fintype.card HistTwo:ℝ)*Kec*Ggeo
        let Wcap:=3*(Fintype.card HistTwo:ℝ)*Kec*Hgeo
        let Cc:=2*(Real.sqrt row.cdout+Wcap)
        let QB:=36*Kf*Ggeo
        let BcolN:=36*Kn*Ggeo
        let Kbox:=actualOldNativeLiteralT0RectBox432 step
        let Z:=18*actualOldT0BoxPriceConstant432 K δQ*(2*((Kbox+2:ℕ):ℝ)+1)^4
        16*(Cc*(3*QB*(Real.sqrt row.cdfine+Ecap)+(Real.sqrt row.cdout+ECcap)*Z)+(row.cdout/4)*Z)≤(step.L:ℝ)*bf∧
        8*(Cc*(3*BcolN*Real.sqrt step.κ+(Real.sqrt row.cdout+ECcap)*1458)+(row.cdout/4)*1458)≤κmin*W:=by
  classical
  let I : Type := {i : (Fin (Jmax+1) × Fin (Jmax+1)) // (4 : ℕ) ≤ i.2.val ∧ i.2.val ≤ i.1.val ∧ i.1.val ≤ i.2.val+1}
  letI : Fintype I := Fintype.ofFinite I
  let hprice:=fun i:I=>actualOldNativeScheduledBeforeLScalarPrices432 i.1.1.val i.1.2.val [] κmin D
    (by trivial) (by have hh:=i.2;omega) i.2.1 i.2.2.1 i.2.2.2 hmin (by simp) hD hDen
  let hT:=fun i:I=>actualOldNativeLiteralT0AffectedBeforeL432 i.1.1.val i.1.2.val κmin κmax D δQ bf
    hmin hbf hQ (hprice i).1 (hprice i).2.2.2.1 (hprice i).2.2.2.2.2
  let l0(i:I):ℝ:=Classical.choose (hT i)
  have hl0(i:I):1≤l0 i:=(Classical.choose_spec (hT i)).1
  let L0:=1+∑i:I,l0 i
  have hL0:1≤L0:=by
    have hh:0≤∑i:I,l0 i:=Finset.sum_nonneg (fun i _=>by linarith [hl0 i])
    unfold L0;linarith
  refine ⟨L0,hL0,fun L hLL=>?_⟩
  have hl(i:I):l0 i≤(L:ℝ):=by
    have hh:l0 i≤∑j:I,l0 j:=Finset.single_le_sum (f:=l0) (fun j _=>by linarith [hl0 j]) (Finset.mem_univ i)
    unfold L0 at hLL;linarith
  let hp:=fun i:I=>(Classical.choose_spec (hT i)).2 (L:ℝ) (hl i)
  let w0(i:I):ℝ:=Classical.choose (hp i)
  have hw0(i:I):0<w0 i:=(Classical.choose_spec (hp i)).1
  let W0:=1+∑i:I,w0 i
  have hW0:0<W0:=by
    have hh:0≤∑i:I,w0 i:=Finset.sum_nonneg (fun i _=>(hw0 i).le)
    unfold W0;linarith
  refine ⟨W0,hW0,fun W hWW Jstart hJs pre post step hA hLs hκ=>?_⟩
  let J:=actualHistCurrentJ432 Jstart pre
  have hP:=actualOldNativeScheduledLiteralHistoryPrefix432 Jstart Jmax hJs pre post step hA
  have hJm:J≤Jmax:=hP.2.1
  have hK:4≤step.J:=hP.2.2.2.2.1
  have hJK:step.J≤J:=hP.2.2.2.2.2.1
  have hKJ:J≤step.J+1:=hP.2.2.2.2.2.2.1
  let i:I:=⟨(⟨J,by omega⟩,⟨step.J,by omega⟩),hK,hJK,hKJ⟩
  have hw:w0 i≤W:=by
    have hh:w0 i≤∑j:I,w0 j:=Finset.single_le_sum (f:=w0) (fun j _=>(hw0 j).le) (Finset.mem_univ i)
    unfold W0 at hWW;linarith
  exact (Classical.choose_spec (hp i)).2 W hw step rfl (by exact_mod_cast hLs) hκ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0AffectedCommonHistoryChoice432
