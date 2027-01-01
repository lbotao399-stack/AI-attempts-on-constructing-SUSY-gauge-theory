import ActualOldNativeExteriorLiftCap432
import ActualHistoryTensorExteriorLift432

/-! Uniform literal original double Bianchi lift: precisely four
target/source finite-axis lifts and two contractions, the actual
correction U' retained. All width losses explicit and before L. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def actualOldNativeDoubleLiftWidth432(w:ℝ):ℝ:=
  actualOldNativeLiftWidth432 4 (actualOldNativeLiftWidth432 4
    (actualOldNativeLiftWidth432 4 (actualOldNativeLiftWidth432 4 w)))

def actualOldNativeDoubleLiftCap432(w M C:ℝ):ℝ:=
  let w1:=actualOldNativeLiftWidth432 4 w
  let w2:=actualOldNativeLiftWidth432 4 w1
  let w3:=actualOldNativeLiftWidth432 4 w2
  let U:=actualOldNativeLiftCap432 4 w C*M
  let V:=actualOldNativeLiftCap432 4 w1 C*(4*actualOldNativeLiftQCap432*U)
  let X:=actualOldNativeLiftCap432 4 w2 C*V
  actualOldNativeLiftCap432 4 w3 C*(U+4*actualOldNativeLiftQCap432*X)

theorem actualOldNativeDoubleLiftWidthPositive432(w:ℝ)(hw:0<w):
    0<actualOldNativeDoubleLiftWidth432 w:=by
  unfold actualOldNativeDoubleLiftWidth432
  exact actualOldNativeLiftWidthPositive432 4 _ (actualOldNativeLiftWidthPositive432 4 _
    (actualOldNativeLiftWidthPositive432 4 _ (actualOldNativeLiftWidthPositive432 4 _ hw)))

theorem actualOldNativeDoubleLiftWidthLe432(w:ℝ)(hw:0<w):
    actualOldNativeDoubleLiftWidth432 w≤w:=by
  unfold actualOldNativeDoubleLiftWidth432
  exact (actualOldNativeLiftWidthLe432 4 _ (actualOldNativeLiftWidthPositive432 4 _
    (actualOldNativeLiftWidthPositive432 4 _ (actualOldNativeLiftWidthPositive432 4 _ hw)))).trans
    ((actualOldNativeLiftWidthLe432 4 _ (actualOldNativeLiftWidthPositive432 4 _
      (actualOldNativeLiftWidthPositive432 4 _ hw))).trans
      ((actualOldNativeLiftWidthLe432 4 _ (actualOldNativeLiftWidthPositive432 4 _ hw)).trans
        (actualOldNativeLiftWidthLe432 4 _ hw)))

theorem actualOldNativeDoubleLiftEntryCap432(F:HistMomentum→Matrix HistTwo HistTwo ℂ)
    (w M C:ℝ)(hw:0<w)(hw1:w≤1/100)(hM:0≤M)(hC:0≤C)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤C)
    (hA:∀I J,AnalyticOnNhd ℂ (fun p=>F p I J) (actualHistoryComplexBox432 w))
    (hB:∀p∈actualHistoryComplexBox432 w,∀I J,‖F p I J‖≤M)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldNativeDoubleLiftWidth432 w))(I J:HistFace 3):
    ‖histDoubleBianchiLift F p I J‖≤actualOldNativeDoubleLiftCap432 w M C:=by
  let w1:=actualOldNativeLiftWidth432 4 w
  let w2:=actualOldNativeLiftWidth432 4 w1
  let w3:=actualOldNativeLiftWidth432 4 w2
  let w4:=actualOldNativeLiftWidth432 4 w3
  let Q:=actualOldNativeLiftQCap432
  let A0:=actualOldNativeLiftCap432 4 w C
  let A1:=actualOldNativeLiftCap432 4 w1 C
  let A2:=actualOldNativeLiftCap432 4 w2 C
  let A3:=actualOldNativeLiftCap432 4 w3 C
  let UR:=A0*M
  let VR:=A1*(4*Q*UR)
  let XR:=A2*VR
  let R:=histEmbedTwoFormMatrix F
  let U:=histLiftTarget (-1) R
  let V:=histLiftTarget (-1) (histContractSource 1 U)
  let X:=histLiftSource 1 V
  let U':HistTensorSymbol:=fun p I J=>U p I J-histContractTarget (-1) X p I J
  have hQ:0≤Q:=by unfold Q actualOldNativeLiftQCap432;positivity
  have hA0:0≤A0:=actualOldNativeLiftCapNonnegative432 4 w C
  have hA1:0≤A1:=actualOldNativeLiftCapNonnegative432 4 w1 C
  have hA2:0≤A2:=actualOldNativeLiftCapNonnegative432 4 w2 C
  have hUR:0≤UR:=by unfold UR;positivity
  have hVR:0≤VR:=by unfold VR;positivity
  have hXR:0≤XR:=by unfold XR;positivity
  have hw1p:0<w1:=actualOldNativeLiftWidthPositive432 4 w hw
  have hw2p:0<w2:=actualOldNativeLiftWidthPositive432 4 w1 hw1p
  have hw3p:0<w3:=actualOldNativeLiftWidthPositive432 4 w2 hw2p
  have h10:w1≤w:=actualOldNativeLiftWidthLe432 4 w hw
  have h21:w2≤w1:=actualOldNativeLiftWidthLe432 4 w1 hw1p
  have h32:w3≤w2:=actualOldNativeLiftWidthLe432 4 w2 hw2p
  have h1small:w1≤1/100:=h10.trans hw1
  have h2small:w2≤1/100:=h21.trans h1small
  have h3small:w3≤1/100:=h32.trans h2small
  have hDom0:=actualHistoryExteriorPhysicalBoxDomain432 w hw (by linarith [Real.pi_gt_three])
  have hDom1:=actualHistoryExteriorPhysicalBoxDomain432 w1 hw1p (by linarith [Real.pi_gt_three])
  have hDom2:=actualHistoryExteriorPhysicalBoxDomain432 w2 hw2p (by linarith [Real.pi_gt_three])
  have hRA:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w) R:=by
    intro I J p hp
    by_cases hi:I.card=2
    · by_cases hj:J.card=2
      · simpa [R,histEmbedTwoFormMatrix,hi,hj] using hA ⟨I,hi⟩ ⟨J,hj⟩ p hp
      · simpa [R,histEmbedTwoFormMatrix,hi,hj] using
          (analyticAt_const:AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)
    · simpa [R,histEmbedTwoFormMatrix,hi] using
        (analyticAt_const:AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)
  have hRB:∀p∈actualHistoryComplexBox432 w,∀I J,‖R p I J‖≤M:=by
    intro p hp I J
    unfold R histEmbedTwoFormMatrix
    split
    · split
      · exact hB p hp _ _
      · simpa using hM
    · simpa using hM
  have hUA:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w1) U:=
    fun I J p hp=>actualHistTensorTargetLiftAnalytic432 (-1) (by simp) _ hDom0 R hRA I J p
      (actualOldNativeThinBoxMono432 _ _ h10 p hp)
  have hUB:∀p∈actualHistoryComplexBox432 w1,∀I J,‖U p I J‖≤UR:=by
    intro p hp I J
    exact actualOldNativeExteriorLiftCap432 (-1) (by simp) 4 (fun p I=>R p I J) w M C hw hw1 hM hC
      hDen (fun K=>hRA K J) (fun q hq K=>hRB q hq K J) p hp I
  have hCA:=actualHistTensorSourceContractAnalytic432 1 _ U hUA
  have hCB:∀p∈actualHistoryComplexBox432 w1,∀I J,‖histContractSource 1 U p I J‖≤4*Q*UR:=
    fun p hp I J=>actualOldNativeExteriorContractCap432 1 (by simp) 4 (fun q K=>U q I K)
      w1 UR (by linarith) hUR (fun q hq K=>hUB q hq I K) p hp J
  have hVA:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w2) V:=
    fun I J p hp=>actualHistTensorTargetLiftAnalytic432 (-1) (by simp) _ hDom1
      (histContractSource 1 U) hCA I J p (actualOldNativeThinBoxMono432 _ _ h21 p hp)
  have hVB:∀p∈actualHistoryComplexBox432 w2,∀I J,‖V p I J‖≤VR:=by
    intro p hp I J
    exact actualOldNativeExteriorLiftCap432 (-1) (by simp) 4
      (fun p I=>histContractSource 1 U p I J) w1 (4*Q*UR) C hw1p h1small (by positivity) hC
      hDen (fun K=>hCA K J) (fun q hq K=>hCB q hq K J) p hp I
  have hXA:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w3) X:=
    fun I J p hp=>actualHistTensorSourceLiftAnalytic432 1 (by simp) _ hDom2 V hVA I J p
      (actualOldNativeThinBoxMono432 _ _ h32 p hp)
  have hXB:∀p∈actualHistoryComplexBox432 w3,∀I J,‖X p I J‖≤XR:=by
    intro p hp I J
    exact actualOldNativeExteriorLiftCap432 1 (by simp) 4 (fun p J=>V p I J) w2 VR C hw2p h2small hVR hC
      hDen (fun K=>hVA I K) (fun q hq K=>hVB q hq I K) p hp J
  have hCXA:=actualHistTensorTargetContractAnalytic432 (-1) _ X hXA
  have hU'A:ActualHistTensorAnalytic432 (actualHistoryComplexBox432 w3) U':=
    fun I J p hp=>(hUA I J p (actualOldNativeThinBoxMono432 _ _ (h32.trans h21) p hp)).sub (hCXA I J p hp)
  have hU'B:∀p∈actualHistoryComplexBox432 w3,∀I J,‖U' p I J‖≤UR+4*Q*XR:=by
    intro p hp I J
    exact (norm_sub_le _ _).trans (add_le_add
      (hUB p (actualOldNativeThinBoxMono432 _ _ (h32.trans h21) p hp) I J)
      (actualOldNativeExteriorContractCap432 (-1) (by simp) 4 (fun q K=>X q K J)
        w3 XR (by linarith) hXR (fun q hq K=>hXB q hq K J) p hp I))
  exact actualOldNativeExteriorLiftCap432 1 (by simp) 4 (fun p K=>U' p I.val K)
    w3 (UR+4*Q*XR) C hw3p h3small (by positivity) hC hDen
    (fun K=>hU'A I.val K) (fun q hq K=>hU'B q hq I.val K) p hp J.val

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeDoubleLiftEntryCap432
