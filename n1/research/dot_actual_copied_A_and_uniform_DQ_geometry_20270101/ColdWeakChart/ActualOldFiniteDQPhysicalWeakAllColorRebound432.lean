import ActualOldFiniteDQPhysicalWeakCompletionRebound432
/-! Three-color aggregate weak error, uniform before physical period at one
fixed roster. The scalar radius is chosen for all three output colors,
not independent numerical fits for each color. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
theorem actualOldFiniteDQPhysicalWeakAllColor432
    (hL:0<L)(r0:I)(member:ActualFirstVariableOffsetChoice L J→I)(K:ℕ)(B ε:ℝ)(hB:0≤B)(hε:0<ε):
    ∃δ:ℝ,0<δ∧∀(N:ℕ+)[NeZero N.val],∀(D:ActualFirstProtectedBondRecord432 N (I:=I) L J),
      D.r0=r0→D.member=member→∀(U:Config N.val)(b:ActualFrameInput N.val)(α:ℝ),0≤α→
      (K:ℝ)*α<δ→(K:ℝ)^2*B*α<δ→‖D.zL‖<δ→‖D.zR‖<δ→
      (∀e,‖actualOldPhysicalLieInput432 b e‖≤B)→
      (∀i j o,(actualOldPhysicalBasedClosedPath432 D.lift D.σL i j o).length≤K)→
      (∀i j o,(actualOldPhysicalBasedClosedPath432 D.lift D.σR i j o).length≤K)→
      (∀d i,(actualOldFiniteConnectorPathRoute432 D d i).length≤K)→
      (∀i j o,∀e∈actualOldJetStoredReads432 D.rootL
        (actualOldPhysicalBasedClosedPath432 D.lift D.σL i j o),
        ‖fundamental (U e)-(1:Mat2)‖≤α ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤α)→
      (∀i j o,∀e∈actualOldJetStoredReads432 D.rootR
        (actualOldPhysicalBasedClosedPath432 D.lift D.σR i j o),
        ‖fundamental (U e)-(1:Mat2)‖≤α ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤α)→
      (∀d i,∀e∈actualOldJetStoredReads432 (actualOldFiniteConnectorPathStart432 D d i)
        (actualOldFiniteConnectorPathRoute432 D d i),
        ‖fundamental (U e)-(1:Mat2)‖≤α ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤α)→
      (actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
        0 D.zL D.zR D.r0 L J D.axis D.member≠0)→
      ∑c:Fin 3,(actualOldDirectProtectedColor432 N U D b c-
        actualFirstRecordRootedBondLinear432 D (fun e=>b (e,c)))^2≤ε^2:=by
  obtain ⟨r0',hr0',h0⟩:=actualOldFiniteDQPhysicalWeakCompletion432 hL r0 member K B (ε/3) hB (by positivity) 0
  obtain ⟨r1',hr1',h1⟩:=actualOldFiniteDQPhysicalWeakCompletion432 hL r0 member K B (ε/3) hB (by positivity) 1
  obtain ⟨r2',hr2',h2⟩:=actualOldFiniteDQPhysicalWeakCompletion432 hL r0 member K B (ε/3) hB (by positivity) 2
  let δ:=min r0' (min r1' r2')
  have hd0:δ≤r0':=min_le_left _ _
  have hd1:δ≤r1':=(min_le_right _ _).trans (min_le_left _ _)
  have hd2:δ≤r2':=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,lt_min hr0' (lt_min hr1' hr2'),?_⟩
  intro N inst D hr hm U b α hα hα1 hα2 hzL hzR hX hLL hLR hLC hRL hRR hRC hn
  have hC:∀c:Fin 3,|actualOldDirectProtectedColor432 N U D b c-
    actualFirstRecordRootedBondLinear432 D (fun e=>b (e,c))|<ε/3:=by
    intro c
    fin_cases c
    · exact h0 N D hr hm U b α hα (hα1.trans_le hd0) (hα2.trans_le hd0)
        (hzL.trans_le hd0) (hzR.trans_le hd0) hX hLL hLR hLC hRL hRR hRC hn
    · exact h1 N D hr hm U b α hα (hα1.trans_le hd1) (hα2.trans_le hd1)
        (hzL.trans_le hd1) (hzR.trans_le hd1) hX hLL hLR hLC hRL hRR hRC hn
    · exact h2 N D hr hm U b α hα (hα1.trans_le hd2) (hα2.trans_le hd2)
        (hzL.trans_le hd2) (hzR.trans_le hd2) hX hLL hLR hLC hRL hRR hRC hn
  calc
    _≤∑c:Fin 3,(ε/3)^2:=Finset.sum_le_sum (fun c _=>by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC c).le 2)
    _≤ε^2:=by simp; nlinarith [sq_nonneg ε]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteDQPhysicalWeakAllColor432
