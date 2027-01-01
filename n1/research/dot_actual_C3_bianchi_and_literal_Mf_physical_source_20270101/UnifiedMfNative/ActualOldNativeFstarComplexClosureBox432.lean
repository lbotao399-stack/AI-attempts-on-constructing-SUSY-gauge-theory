import ActualOldNativeFstarUniformAnalytic432
import ActualHistoryLocalBoxIdentity432
import ActualHistoryExteriorLiftPhysicalBox432
import ActualHistoryBianchiMatrixLift432

/-! Actual literal Fstar real closure extends to the same
before-L complex box. Only the genuine real closure is still
a named input here; no off-box or independent three-form source. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldNativeFstarComplexClosureBox432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (w:ℝ)(hw:0<w)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (actualOrdinaryFstar S step row) p)
    (hReal:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→
      actualOrdinaryFstar S step row p*histD1 p=0 ∧
      histD1star p*actualOrdinaryFstar S step row p=0):
    ∀p∈actualHistoryComplexBox432 w,
      actualOrdinaryFstar S step row p*histD1 p=0 ∧
      histD1star p*actualOrdinaryFstar S step row p=0:=by
  let a:Fin 4→ℝ:=fun _=>-(Real.pi+w)
  let b:Fin 4→ℝ:=fun _=>Real.pi+w
  let F:=actualOrdinaryFstar S step row
  have hab:∀i,a i<b i:=by intro i;dsimp [a,b];linarith [Real.pi_pos]
  have hBox:actualHistoryComplexBox432 w=actualHistoryOpenRectBox432 a b w:=by
    ext p
    simp only [actualHistoryComplexBox432,actualHistoryOpenRectBox432,actualHistoryComplexRectangle432,
      Set.mem_setOf_eq,a,b,abs_lt]
    exact ⟨fun h i=>⟨(h i).1.1,(h i).1.2,(h i).2.1,(h i).2.2⟩,
      fun h i=>⟨⟨(h i).1,(h i).2.1⟩,⟨(h i).2.2.1,(h i).2.2.2⟩⟩⟩
  have hr (I:HistFace 2)(j:Fin 4):Set.EqOn
      (fun p=>(F p*histD1 p) I j) (fun _=>0) (actualHistoryOpenRectBox432 a b w):=by
    apply actualHistoryFourAxisBoxIdentity432 _ _ a b w hab hw
    · intro p hp
      exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualHistoryMatrixMulAnalyticAt432 _ _ p (hA p (hBox.symm ▸ hp)) (actualHistD1AnalyticAt432 p))) I)) j
    · exact analyticOnNhd_const
    · intro p hp hRealP
      rw [(hReal p (hBox.symm ▸ hp) hRealP).1]
      rfl
  have hl (i:Fin 4)(I:HistFace 2):Set.EqOn
      (fun p=>(histD1star p*F p) i I) (fun _=>0) (actualHistoryOpenRectBox432 a b w):=by
    apply actualHistoryFourAxisBoxIdentity432 _ _ a b w hab hw
    · intro p hp
      exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp
        (actualHistoryMatrixMulAnalyticAt432 _ _ p (actualHistD1starAnalyticAt432 p) (hA p (hBox.symm ▸ hp)))) i)) I
    · exact analyticOnNhd_const
    · intro p hp hRealP
      rw [(hReal p (hBox.symm ▸ hp) hRealP).2]
      rfl
  intro p hp
  exact ⟨Matrix.ext (fun I j=>hr I j (hBox ▸ hp)),Matrix.ext (fun i I=>hl i I (hBox ▸ hp))⟩

theorem actualOldNativeFstarDoubleBianchiBox432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (w:ℝ)(hw:0<w)(hw':w<Real.pi)
    (hA:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (actualOrdinaryFstar S step row) p)
    (hReal:∀p∈actualHistoryComplexBox432 w,(∀i,(p i).im=0)→
      actualOrdinaryFstar S step row p*histD1 p=0 ∧
      histD1star p*actualOrdinaryFstar S step row p=0):
    let F:=actualOrdinaryFstar S step row
    (∀I K,AnalyticOnNhd ℂ (fun p=>histDoubleBianchiLift F p I K)
      (actualHistoryComplexBox432 w)) ∧
    ∀p∈actualHistoryComplexBox432 w,
      histDnextStar 2 p*histDoubleBianchiLift F p*histDnext 2 p=F p:=by
  let F:=actualOrdinaryFstar S step row
  have hC:=actualOldNativeFstarComplexClosureBox432 S step row w hw hA hReal
  exact actualHistDoubleBianchiMatrix432 (actualHistoryComplexBox432 w)
    (actualHistoryExteriorPhysicalBoxDomain432 w hw hw') F
    (fun I K p hp=>(analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (hA p hp)) I)) K)
    (fun p hp=>(hC p hp).2) (fun p hp=>(hC p hp).1)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarComplexClosureBox432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarDoubleBianchiBox432
