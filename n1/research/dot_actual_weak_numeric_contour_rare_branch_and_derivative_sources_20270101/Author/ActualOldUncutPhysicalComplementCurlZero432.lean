import ActualOldUncutCenteredPhysicalLinearTransfer432
import ActualHistoryExteriorD2D1432

/-! Actual uncut complement N annihilates the original outgoing
positive J_o d1 curvature profile, not arbitrary coarse two-form
rows. Literal corrected Ntop/Nbottom and d2 d1=0, then same native
physical DFT and exact centered coarse E1. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open scoped BigOperators Matrix

theorem actualOldOutgoingComplementSymbolCurlZero432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)
    (hJ:let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
      (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ*
        actualJSymbol O row.σout row.cdout row.outRoot p=actualModifiedH O row.σout p)
    (hK:let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
      IsUnit (actualModifiedHinv O row.σout p))
    (hJd:let O:=actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step
      actualComplexSymbolDual (actualJSymbol O row.σout row.cdout row.outRoot) p=
        (actualJSymbol O row.σout row.cdout row.outRoot p)ᴴ):
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    actualOrdinaryN S step row p*(actualJSymbol O row.σout row.cdout row.outRoot p*histD1 p)=0:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let J:=actualJSymbol O row.σout row.cdout row.outRoot p
  let K:=actualModifiedHinv O row.σout p
  have hKI:K*(Jᴴ*J)=1:=by
    rw [hJ]
    unfold actualModifiedH
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK)
  have hTop:actualOrdinaryNtop S step row p*(J*histD1 p)=0:=by
    unfold actualOrdinaryNtop actualOrdinaryPj
    rw [hJd]
    change (1-J*K*Jᴴ)*(J*histD1 p)=0
    calc
      _=J*histD1 p-J*(K*(Jᴴ*J))*histD1 p:=by noncomm_ring
      _=0:=by rw [hKI,Matrix.mul_one,sub_self]
  have hBot:actualOrdinaryNbottom S step row p*(J*histD1 p)=0:=by
    unfold actualOrdinaryNbottom
    rw [hJd]
    change actualOrdinaryC3root S step row p*histDnext 2 p*K*Jᴴ*(J*histD1 p)=0
    calc
      _=actualOrdinaryC3root S step row p*histDnext 2 p*(K*(Jᴴ*J))*histD1 p:=by noncomm_ring
      _=actualOrdinaryC3root S step row p*(histDnext 2 p*histD1 p):=by
        rw [hKI,Matrix.mul_one,Matrix.mul_assoc]
      _=0:=by rw [actualHistD2D1Zero432,Matrix.mul_zero]
  ext i j
  cases i with
  | inl i=>exact congrFun (congrFun hTop i) j
  | inr i=>exact congrFun (congrFun hBot i) j

end
end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredComplement M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step

theorem actualOldOutgoingCoarseJModeByBasis432(a:HistAlias M.val)(w:Fin 4×Fin 3→ℂ)(f:CC C):
    actualOldCoarseLinearJMode432 steps step row a w f=
      ∑v:HistDoubledTwo,∑c:Fin 3,actualOldCoarseJAmplitude432 steps step row a w v c*
        actualOldFullCoarseBasis432 a v c f:=by
  classical
  unfold actualOldCoarseLinearJMode432 actualOldFullCoarseBasis432 actualOldUncutCoarseMode432
  simp only [actualOldNativeDFT432]
  simp [Finset.sum_ite_eq',Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem actualOldPhysicalComplexActionFiniteSum432{A B J:Type}[Fintype A][Fintype B][Fintype J]
    (L:Matrix A B ℝ)(u:J→B→ℂ):
    actualPhysicalComplexMatrixAction432 L (fun e=>∑j:J,u j e)=
      fun e=>∑j:J,actualPhysicalComplexMatrixAction432 L (u j) e:=by
  funext e
  unfold actualPhysicalComplexMatrixAction432
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem actualOldOutgoingComplementModeZero432
    (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
    (cutC:Paper.Lattice M)
    (bank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a))
    (a:HistAlias M.val)(w:Fin 4×Fin 3→ℂ)(u:K):
    actualPhysicalComplexMatrixAction432 (actualOldUncutFlatN432 (M:=M) steps step row)
      (actualOldCoarseLinearJMode432 steps step row a w) u=0:=by
  let G:=bank a
  have hJ:=actualOldOutgoingComplementSymbolCurlZero432 steps step row (actualOldMeshP432 a)
    G.hJ G.hK.2 G.hJd
  simp_rw [actualOldOutgoingCoarseJModeByBasis432 steps step row a w,
    actualOldPhysicalComplexActionFiniteSum432,actualPhysicalComplexMatrixActionScale432,
    actualOldFullCoarseBasis432,actualOldUncutNModeRead432 steps step row hN cutC _
      (actualPhysicalCenteredMeshInBox432 M a)]
  have he:(∑v:HistDoubledTwo,∑i:Fin 4,
      actualOrdinaryN S step row (actualOldMeshP432 a) u.2.1 v*
       (actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a)*
          histD1 (actualOldMeshP432 a)) v i*w(i,u.2.2))=0:=by
    rw [Finset.sum_comm]
    simp_rw [←mul_assoc,←Finset.sum_mul]
    change ∑i:Fin 4,(actualOrdinaryN S step row (actualOldMeshP432 a)*
      (actualJSymbol O row.σout row.cdout row.outRoot (actualOldMeshP432 a)*
          histD1 (actualOldMeshP432 a))) u.2.1 i*w(i,u.2.2)=0
    rw [hJ];simp
  unfold actualOldCoarseJAmplitude432
  simp [Finset.sum_ite_eq',Finset.mul_sum,Finset.sum_mul,mul_assoc,mul_comm,mul_left_comm,←he]

theorem actualOldUncutCenteredPhysicalComplementCurlZero432
    (hN:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualOrdinaryN S step row)))
    (hellC:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum
      (actualEllSymbol O row.σout row.cdout row.outRoot)))
    (cutC:Paper.Lattice M)
    (bank:∀a:HistAlias M.val,ActualOldCorrectedMeshSymbolGramInputs432 steps step row (actualOldMeshP432 a))
    (B0:FirstStationaryPotential M):
    actualOldUncutFlatN432 (M:=M) steps step row *ᵥ
      actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC B0=0:=by
  funext u
  have hR:=actualPhysicalComplexMatrixActionReal432
    (actualOldUncutFlatN432 (M:=M) steps step row)
    (actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC B0) u
  simp_rw [actualOldCoarseCenteredE1ModeExpansion432 steps step row cutC B0 hellC,
    actualOldPhysicalComplexActionFiniteSum432] at hR
  simp_rw [actualOldOutgoingComplementModeZero432 steps step row hN cutC bank] at hR
  simp at hR
  exact_mod_cast hR.symm

end
end Step17Source.Occupied.Marked
