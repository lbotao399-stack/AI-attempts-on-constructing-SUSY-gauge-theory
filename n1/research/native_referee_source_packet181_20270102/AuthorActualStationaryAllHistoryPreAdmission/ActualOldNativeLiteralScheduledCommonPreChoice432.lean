import ActualOldNativeLiteralScheduledPreChoiceAtSelector432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000

/-- One common selector and block cutoff for every actual admitted
adjacent filter index in the bounded original chronology; one subsequent
noise cutoff. The finite set is actual index pairs, not histories;
its size does not grow with history length or lattice periods. -/
theorem actualOldNativeLiteralScheduledCommonPreChoice432
    (Jmax:ℕ)(κmin D δ bf:ℝ)
    (hmin:0<κmin)(hD:0≤D)(hδ:0<δ)(hbf:0<bf)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D):
    ∃Rsel L0:ℝ,0<Rsel∧1≤L0∧∀L:ℝ,L0≤L→
      ∃W0:ℝ,0<W0∧∀W:ℝ,W0≤W→
      ∀J K:ℕ,J≤Jmax→4≤K→K≤J→J≤K+1→
        let row:=actualOldNativeC3CompleteScheduledRow432 J K κmin D
        let η:=actualOldNativeScheduledFiveRate432 J K κmin D
        let Kf:=actualOldNativeScheduledMfCap432 J K κmin D
        let Kn:=actualOldNativeScheduledMnCap432 J K κmin D
        let Ke:=actualOldHistUniformEllCap432 J κmin row
        let Kec:=actualOldHistUniformEllCap432 K κmin (actualOldNativeScheduledOutEllRow432 J K κmin D)
        let G:=actualOldNativeLiftGeom432 η
        let H:=actualOldNativeLiftGeom432 (η/2)
        let Ecap:=3*(Fintype.card HistTwo:ℝ)*Ke*G
        let Ccap:=Real.sqrt row.cdout+3*(Fintype.card HistTwo:ℝ)*Kec*H
        Rsel⁻¹≤η/2∧actualOldNativeC3BlockSquareThreshold432 J κmin D≤L^2∧
        (∀v:ActualPhysicalRowScalars,bf≤v.bf→v.rsel=Rsel→
          24*(36*Kf*G)*Ccap≤L^2*(Real.sqrt row.cdfine*δ)∧
          12*(36*Kf*G)*Ccap*Real.sqrt row.cdfine≤L^2*v.bf∧
          24*(36*Kf*G)*Ccap*Ecap*(256*256*(max 1 v.rsel)^4+1)≤L^2*v.bf)∧
        24*(36*Kn*G)*Ccap≤Real.sqrt κmin*W:=by
  classical
  let I : Type := {i : (Fin (Jmax+1) × Fin (Jmax+1)) // (4 : ℕ) ≤ i.2.val ∧ i.2.val ≤ i.1.val ∧ i.1.val ≤ i.2.val+1}
  letI : Fintype I := Fintype.ofFinite I
  let η (i:I):=actualOldNativeScheduledFiveRate432 i.1.1.val i.1.2.val κmin D
  let hprice:=fun i:I=>actualOldNativeScheduledBeforeLScalarPrices432 i.1.1.val i.1.2.val [] κmin D
    (by trivial) (by have hh:=i.2;omega) i.2.1 i.2.2.1 i.2.2.2 hmin (by simp) hD hDen
  have hη (i:I):0<η i:=(hprice i).2.1
  let Rsel:=1+∑i:I,2/η i
  have hR:0<Rsel:=by
    have hh:0≤∑i:I,2/η i:=Finset.sum_nonneg (fun i _=>div_nonneg (by norm_num) (hη i).le)
    unfold Rsel;linarith
  have hRi (i:I):Rsel⁻¹≤η i/2:=by
    have hi:2/η i≤∑j:I,2/η j:=Finset.single_le_sum (f:=fun j=>2/η j)
      (fun j _=>div_nonneg (by norm_num) (hη j).le) (Finset.mem_univ i)
    have hh:2/η i≤Rsel:=by unfold Rsel;linarith
    have hv: Rsel⁻¹≤(2/η i)⁻¹:=(inv_le_inv₀ hR (div_pos (by norm_num) (hη i))).2 hh
    simpa only [inv_div] using hv
  let hT:=fun i:I=>actualOldNativeLiteralScheduledPreChoiceAtSelector432 i.1.1.val i.1.2.val κmin D δ bf Rsel
    hmin hδ hbf (hprice i).1 (hη i)
  let l0 (i:I):ℝ:=Classical.choose (hT i)
  have hl0 (i:I):1≤l0 i:=(Classical.choose_spec (hT i)).1
  let L0:=1+∑i:I,l0 i
  have hL0:1≤L0:=by
    have hh:0≤∑i:I,l0 i:=Finset.sum_nonneg (fun i _=>by linarith [hl0 i])
    unfold L0;linarith
  refine ⟨Rsel,L0,hR,hL0,fun L hLL=>?_⟩
  have hl (i:I):l0 i≤L:=by
    have hh:l0 i≤∑j:I,l0 j:=Finset.single_le_sum (f:=l0) (fun j _=>by linarith [hl0 j]) (Finset.mem_univ i)
    unfold L0 at hLL;linarith
  let hp:=fun i:I=>(Classical.choose_spec (hT i)).2 L (hl i)
  let w0(i:I):ℝ:=Classical.choose (hp i).2.2
  have hw0(i:I):0<w0 i:=(Classical.choose_spec (hp i).2.2).1
  let W0:=1+∑i:I,w0 i
  have hW0:0<W0:=by
    have hh:0≤∑i:I,w0 i:=Finset.sum_nonneg (fun i _=>(hw0 i).le)
    unfold W0;linarith
  refine ⟨W0,hW0,fun W hWW J K hJm hK hJK hKJ=>?_⟩
  let i:I:=⟨(⟨J,by omega⟩,⟨K,by omega⟩),hK,hJK,hKJ⟩
  have hw:w0 i≤W:=by
    have hh:w0 i≤∑j:I,w0 j:=Finset.single_le_sum (f:=w0) (fun j _=>(hw0 j).le) (Finset.mem_univ i)
    unfold W0 at hWW;linarith
  exact ⟨hRi i,(hp i).2.1,(hp i).1,(Classical.choose_spec (hp i).2.2).2 W hw⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralScheduledCommonPreChoice432
