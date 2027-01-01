import ActualOldGroupedSignCompleteSummability432

/-! Exact actual old native massless overlap entry from complete
grouped sign path coefficient. The identity half is separate,
and the native grading factor is the literal diagonal Γ. No
caller-supplied summability for actual real capped sign bank. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldGroupedDEntryCLM432(i j:OldFermionFiber):OldColorSpinBlock→L[ℂ]ℂ:=
  LinearMap.toContinuousLinearMap {
    toFun B:=(1/2:ℂ)*gradingSpin i.1 i.1*B i j
    map_add' A B:=by simp;ring
    map_smul' a B:=by simp;ring
  }

theorem actualOldNativeGradeDiagonal432 (a b:Fin 4):
    gradingSpin a b=if a=b then gradingSpin a a else 0:=by
  fin_cases a <;> fin_cases b <;> decide

theorem actualOldNativeChirMulEntry432(A:Op n)(x y:Site n)(i j:OldFermionFiber):
    (chir*A) (x,i) (y,j)=gradingSpin i.1 i.1*A (x,i) (y,j):=by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single (x,i)]
  · simp [chir,liftSpin]
  · intro q _ hq
    obtain ⟨z,a,b⟩:=q
    by_cases h:x=z∧i.2=b
    · rcases h with ⟨hz,hb⟩
      have ha:i.1≠a:=by
        intro ha
        apply hq
        obtain ⟨c,d⟩:=i
        simp_all
      simp [chir,liftSpin,hz,hb,actualOldNativeGradeDiagonal432 i.1 a,ha]
    · simp [chir,liftSpin,h]
  · simp

/-- Native original overlap entry equals identity half plus the
literal complete actual grouped D bank on true admitted U.
The global all-real cap price establishes countable Summable;
the physical admission remains necessary for equality to the
native D rather than its smooth grouped extension. -/
theorem actualOldFullGroupedDRead432 {k:ℕ}(hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (U:Config n)(x y:Site n)(i j:OldFermionFiber)
    (hSlack:‖slack (wilsonH U)‖≤1023/1024)
    (hBall:∀a b:Site n,
      actualOldBlockHSsq (actualOldSiteBlock ((slack (wilsonH U))^k) a b)≤
        12*(1023/1024:ℝ)^(2*k)):
    overlap U (x,i) (y,j)=(1/2:ℂ)*(1:Op n) (x,i) (y,j)+
      ∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        actualOldTrueGroupedDPathCoeff U x y (actualOldFullGroupedDegreeDecode432 d) i j:=by
  have hSum:=actualOldFullGroupedDegree_summable432 k hBudget U x y
  have hRead:=actualOldFullGroupedPolarityRead432 hk U x y hSlack hBall hSum
  have hEntry:=congrArg (actualOldGroupedDEntryCLM432 i j) hRead
  rw [(actualOldGroupedDEntryCLM432 i j).map_tsum hSum] at hEntry
  have hExact:(∑' d:ActualOldFullGroupedDegreeLabel432 n k,
      actualOldTrueGroupedDPathCoeff U x y (actualOldFullGroupedDegreeDecode432 d) i j)=
      (1/2:ℂ)*gradingSpin i.1 i.1*polarity (wilsonH U) (x,i) (y,j):=by
    simpa [actualOldGroupedDEntryCLM432,actualOldTrueGroupedDPathCoeff,
      actualOldGroupedDPathCoeff,actualOldSiteBlock] using hEntry
  rw [hExact]
  unfold overlap
  rw [Matrix.smul_apply,Matrix.add_apply,actualOldNativeChirMulEntry432]
  ring

/-- Identity half vanishes between genuinely distinct original
slots, in particular E1 opposite chirality. This theorem
does not identify a real low field with an arbitrary offcap
projection. -/
theorem actualOldFullGroupedDRead_offDiagonal432 {k:ℕ}(hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (U:Config n)(x y:Site n)(i j:OldFermionFiber)(hij:(x,i)≠(y,j))
    (hSlack:‖slack (wilsonH U)‖≤1023/1024)
    (hBall:∀a b:Site n,
      actualOldBlockHSsq (actualOldSiteBlock ((slack (wilsonH U))^k) a b)≤
        12*(1023/1024:ℝ)^(2*k)):
    overlap U (x,i) (y,j)=
      ∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        actualOldTrueGroupedDPathCoeff U x y (actualOldFullGroupedDegreeDecode432 d) i j:=by
  rw [actualOldFullGroupedDRead432 hk hBudget U x y i j hSlack hBall]
  simp [Matrix.one_apply,hij]

end
end XuGap.ActualMicroscopicRowsU01
