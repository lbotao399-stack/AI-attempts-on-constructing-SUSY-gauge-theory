import ActualNativePhysicalAFAGField432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local notation "F" => ActualOldNativeSpinSite432 n
local notation "G" => ActualOldNativeSpinSite432 m
local notation "C" => ActualOldNativeSpinCompression432 n m

/-- Exact row and column transfer through the literal AF/AG physical
projection. The identity and restricted smooth adjoint/column blocks
are bounded in the original path bank without a new fit. -/
theorem actualNativeAFEnvelopeBudget432(S:ActualCountableColorPath F G Read)(P:ActualNativeCommonPathJetEnvelope432 S)(z:ℂ)(b0 b1 b2:ℝ≥0∞)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e0) b0)
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e1) b1)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e2) b2):
    let A:=actualOldNativeColorAF432 S z
    let E:=actualNativeAFEnvelope432 S P z
    let t:=ENNReal.ofReal ‖Complex.exp (z/2)‖
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) (1+t*b0)∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) (0+t*b1)∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) (0+t*b2):=by
  let A:=actualOldNativeColorAF432 S z
  let E:=actualNativeAFEnvelope432 S P z
  let w:=Complex.exp (z/2)
  let t:=ENNReal.ofReal ‖w‖
  let I0:ActualCountableColorPath F F Read:=ActualCountableColorPath.one
  let I1:ActualNativeCommonPathJetEnvelope432 I0:=actualNativePathOneEnvelope432
  have hI:=actualNativeIdentityPathEnvelopeBudget432 (I:=F) (Read:=Read)
  have hI0:=actualNativePathEnvelopeRestrictRowsBudget432 I0 actualNativeFinePlusEmb432 I1.e0 _ hI.1
  let Sa0:=actualNativePathCommonJetAdj432 S P
  have hSa0:=actualNativePathEnvelopeAdjBudget432 S P.e0 b0 h0
  have hSs0:=actualNativePathEnvelopeScaleBudget432 S.adj Sa0.e0 w b0 hSa0
  let Ss0:=actualNativePathCommonJetScale432 S.adj Sa0 w
  have hS0:=actualNativePathEnvelopeRestrictRowsBudget432 (S.adj.scale w) actualNativeCoarseMinusEmb432 Ss0.e0 (t*b0) hSs0
  let A0:=actualNativePathRestrictRows432 I0 actualNativeFinePlusEmb432
  let B0:=actualNativePathRestrictRows432 (S.adj.scale w) actualNativeCoarseMinusEmb432
  let f0:=(actualNativePathCommonJetRestrictRows432 I0 actualNativeFinePlusEmb432 I1).e0
  let g0:=(actualNativePathCommonJetRestrictRows432 (S.adj.scale w) actualNativeCoarseMinusEmb432 Ss0).e0
  let N0:=actualNativePathEnvelopePriceBank432 (A0.row B0) (fun i j=>match i with | .inl p=>f0 p j | .inr p=>g0 p j)
  have hN0:=actualNativePathEnvelopeRowBudget432 A0 B0 f0 g0 _ _ hI0 hS0
  have he0(i:C×Fin 3)(j:F×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e0) i j=
      actualOldNativeColorPathMatrixPrice432 N0 i j:=by
    rcases i with ⟨i,c⟩
    cases i <;> rfl
  have hI1:=actualNativePathEnvelopeRestrictRowsBudget432 I0 actualNativeFinePlusEmb432 I1.e1 _ hI.2.1
  let Sa1:=actualNativePathCommonJetAdj432 S P
  have hSa1:=actualNativePathEnvelopeAdjBudget432 S P.e1 b1 h1
  have hSs1:=actualNativePathEnvelopeScaleBudget432 S.adj Sa1.e1 w b1 hSa1
  let Ss1:=actualNativePathCommonJetScale432 S.adj Sa1 w
  have hS1:=actualNativePathEnvelopeRestrictRowsBudget432 (S.adj.scale w) actualNativeCoarseMinusEmb432 Ss1.e1 (t*b1) hSs1
  let A1:=actualNativePathRestrictRows432 I0 actualNativeFinePlusEmb432
  let B1:=actualNativePathRestrictRows432 (S.adj.scale w) actualNativeCoarseMinusEmb432
  let f1:=(actualNativePathCommonJetRestrictRows432 I0 actualNativeFinePlusEmb432 I1).e1
  let g1:=(actualNativePathCommonJetRestrictRows432 (S.adj.scale w) actualNativeCoarseMinusEmb432 Ss1).e1
  let N1:=actualNativePathEnvelopePriceBank432 (A1.row B1) (fun i j=>match i with | .inl p=>f1 p j | .inr p=>g1 p j)
  have hN1:=actualNativePathEnvelopeRowBudget432 A1 B1 f1 g1 _ _ hI1 hS1
  have he1(i:C×Fin 3)(j:F×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e1) i j=
      actualOldNativeColorPathMatrixPrice432 N1 i j:=by
    rcases i with ⟨i,c⟩
    cases i <;> rfl
  have hI2:=actualNativePathEnvelopeRestrictRowsBudget432 I0 actualNativeFinePlusEmb432 I1.e2 _ hI.2.2
  let Sa2:=actualNativePathCommonJetAdj432 S P
  have hSa2:=actualNativePathEnvelopeAdjBudget432 S P.e2 b2 h2
  have hSs2:=actualNativePathEnvelopeScaleBudget432 S.adj Sa2.e2 w b2 hSa2
  let Ss2:=actualNativePathCommonJetScale432 S.adj Sa2 w
  have hS2:=actualNativePathEnvelopeRestrictRowsBudget432 (S.adj.scale w) actualNativeCoarseMinusEmb432 Ss2.e2 (t*b2) hSs2
  let A2:=actualNativePathRestrictRows432 I0 actualNativeFinePlusEmb432
  let B2:=actualNativePathRestrictRows432 (S.adj.scale w) actualNativeCoarseMinusEmb432
  let f2:=(actualNativePathCommonJetRestrictRows432 I0 actualNativeFinePlusEmb432 I1).e2
  let g2:=(actualNativePathCommonJetRestrictRows432 (S.adj.scale w) actualNativeCoarseMinusEmb432 Ss2).e2
  let N2:=actualNativePathEnvelopePriceBank432 (A2.row B2) (fun i j=>match i with | .inl p=>f2 p j | .inr p=>g2 p j)
  have hN2:=actualNativePathEnvelopeRowBudget432 A2 B2 f2 g2 _ _ hI2 hS2
  have he2(i:C×Fin 3)(j:F×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i j=
      actualOldNativeColorPathMatrixPrice432 N2 i j:=by
    rcases i with ⟨i,c⟩
    cases i <;> rfl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i
    change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A E.e0) i ≤ _
    calc
      _=actualOldNativeColorPathRowPrice432 N0 i:=tsum_congr (he0 i)
      _≤_:=by
        convert hN0.1 i using 1 <;> first | rfl | (apply tsum_congr; intro j; rcases i with ⟨i,c⟩; cases i <;> rfl)
  · intro j
    change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A E.e0) j ≤ _
    calc
      _=actualOldNativeColorPathColPrice432 N0 j:=tsum_congr (fun i=>he0 i j)
      _≤_:=by
        convert hN0.2 j using 1 <;> first | rfl | (apply tsum_congr; rintro ⟨i,c⟩; cases i <;> rfl)
  · intro i
    change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A E.e1) i ≤ _
    calc
      _=actualOldNativeColorPathRowPrice432 N1 i:=tsum_congr (he1 i)
      _≤_:=by
        convert hN1.1 i using 1 <;> first | rfl | (apply tsum_congr; intro j; rcases i with ⟨i,c⟩; cases i <;> rfl)
  · intro j
    change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A E.e1) j ≤ _
    calc
      _=actualOldNativeColorPathColPrice432 N1 j:=tsum_congr (fun i=>he1 i j)
      _≤_:=by
        convert hN1.2 j using 1 <;> first | rfl | (apply tsum_congr; rintro ⟨i,c⟩; cases i <;> rfl)
  · intro i
    change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i ≤ _
    calc
      _=actualOldNativeColorPathRowPrice432 N2 i:=tsum_congr (he2 i)
      _≤_:=by
        convert hN2.1 i using 1 <;> first | rfl | (apply tsum_congr; intro j; rcases i with ⟨i,c⟩; cases i <;> rfl)
  · intro j
    change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) j ≤ _
    calc
      _=actualOldNativeColorPathColPrice432 N2 j:=tsum_congr (fun i=>he2 i j)
      _≤_:=by
        convert hN2.2 j using 1 <;> first | rfl | (apply tsum_congr; rintro ⟨i,c⟩; cases i <;> rfl)
#print axioms actualNativeAFEnvelopeBudget432

theorem actualNativeAGEnvelopeBudget432(S:ActualCountableColorPath F G Read)(P:ActualNativeCommonPathJetEnvelope432 S)(z:ℂ)(b0 b1 b2:ℝ≥0∞)
    (h0:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e0) b0)
    (h1:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e1) b1)
    (h2:ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 S P.e2) b2):
    let A:=actualOldNativeColorAG432 S z
    let E:=actualNativeAGEnvelope432 S P z
    let t:=ENNReal.ofReal ‖Complex.exp (z/2)‖
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e0) (t*b0+1)∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e1) (t*b1+0)∧
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 A E.e2) (t*b2+0):=by
  let A:=actualOldNativeColorAG432 S z
  let E:=actualNativeAGEnvelope432 S P z
  let w:=Complex.exp (z/2)
  let t:=ENNReal.ofReal ‖w‖
  let I0:ActualCountableColorPath G G Read:=ActualCountableColorPath.one
  let I1:ActualNativeCommonPathJetEnvelope432 I0:=actualNativePathOneEnvelope432
  have hI:=actualNativeIdentityPathEnvelopeBudget432 (I:=G) (Read:=Read)
  have hI0:=actualNativePathEnvelopeRestrictRowsBudget432 I0 actualNativeCoarseMinusEmb432 I1.e0 _ hI.1
  let Ss0:=actualNativePathCommonJetScale432 S P w
  have hSs0:=actualNativePathEnvelopeScaleBudget432 S P.e0 w b0 h0
  have hS0:=actualNativePathEnvelopeRestrictRowsBudget432 (S.scale w) actualNativeFinePlusEmb432 Ss0.e0 (t*b0) hSs0
  let A0:=actualNativePathRestrictRows432 (S.scale w) actualNativeFinePlusEmb432
  let B0:=actualNativePathRestrictRows432 I0 actualNativeCoarseMinusEmb432
  let f0:=(actualNativePathCommonJetRestrictRows432 (S.scale w) actualNativeFinePlusEmb432 Ss0).e0
  let g0:=(actualNativePathCommonJetRestrictRows432 I0 actualNativeCoarseMinusEmb432 I1).e0
  let N0:=actualNativePathEnvelopePriceBank432 (A0.row B0) (fun i j=>match i with | .inl p=>f0 p j | .inr p=>g0 p j)
  have hN0:=actualNativePathEnvelopeRowBudget432 A0 B0 f0 g0 _ _ hS0 hI0
  have he0(i:C×Fin 3)(j:G×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e0) i j=
      actualOldNativeColorPathMatrixPrice432 N0 i j:=by
    rcases i with ⟨i,c⟩
    cases i <;> rfl
  have hI1:=actualNativePathEnvelopeRestrictRowsBudget432 I0 actualNativeCoarseMinusEmb432 I1.e1 _ hI.2.1
  let Ss1:=actualNativePathCommonJetScale432 S P w
  have hSs1:=actualNativePathEnvelopeScaleBudget432 S P.e1 w b1 h1
  have hS1:=actualNativePathEnvelopeRestrictRowsBudget432 (S.scale w) actualNativeFinePlusEmb432 Ss1.e1 (t*b1) hSs1
  let A1:=actualNativePathRestrictRows432 (S.scale w) actualNativeFinePlusEmb432
  let B1:=actualNativePathRestrictRows432 I0 actualNativeCoarseMinusEmb432
  let f1:=(actualNativePathCommonJetRestrictRows432 (S.scale w) actualNativeFinePlusEmb432 Ss1).e1
  let g1:=(actualNativePathCommonJetRestrictRows432 I0 actualNativeCoarseMinusEmb432 I1).e1
  let N1:=actualNativePathEnvelopePriceBank432 (A1.row B1) (fun i j=>match i with | .inl p=>f1 p j | .inr p=>g1 p j)
  have hN1:=actualNativePathEnvelopeRowBudget432 A1 B1 f1 g1 _ _ hS1 hI1
  have he1(i:C×Fin 3)(j:G×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e1) i j=
      actualOldNativeColorPathMatrixPrice432 N1 i j:=by
    rcases i with ⟨i,c⟩
    cases i <;> rfl
  have hI2:=actualNativePathEnvelopeRestrictRowsBudget432 I0 actualNativeCoarseMinusEmb432 I1.e2 _ hI.2.2
  let Ss2:=actualNativePathCommonJetScale432 S P w
  have hSs2:=actualNativePathEnvelopeScaleBudget432 S P.e2 w b2 h2
  have hS2:=actualNativePathEnvelopeRestrictRowsBudget432 (S.scale w) actualNativeFinePlusEmb432 Ss2.e2 (t*b2) hSs2
  let A2:=actualNativePathRestrictRows432 (S.scale w) actualNativeFinePlusEmb432
  let B2:=actualNativePathRestrictRows432 I0 actualNativeCoarseMinusEmb432
  let f2:=(actualNativePathCommonJetRestrictRows432 (S.scale w) actualNativeFinePlusEmb432 Ss2).e2
  let g2:=(actualNativePathCommonJetRestrictRows432 I0 actualNativeCoarseMinusEmb432 I1).e2
  let N2:=actualNativePathEnvelopePriceBank432 (A2.row B2) (fun i j=>match i with | .inl p=>f2 p j | .inr p=>g2 p j)
  have hN2:=actualNativePathEnvelopeRowBudget432 A2 B2 f2 g2 _ _ hS2 hI2
  have he2(i:C×Fin 3)(j:G×Fin 3):actualOldNativeColorPathMatrixPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i j=
      actualOldNativeColorPathMatrixPrice432 N2 i j:=by
    rcases i with ⟨i,c⟩
    cases i <;> rfl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i
    change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A E.e0) i ≤ _
    calc
      _=actualOldNativeColorPathRowPrice432 N0 i:=tsum_congr (he0 i)
      _≤_:=by
        convert hN0.1 i using 1 <;> first | rfl | (apply tsum_congr; intro j; rcases i with ⟨i,c⟩; cases i <;> rfl)
  · intro j
    change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A E.e0) j ≤ _
    calc
      _=actualOldNativeColorPathColPrice432 N0 j:=tsum_congr (fun i=>he0 i j)
      _≤_:=by
        convert hN0.2 j using 1 <;> first | rfl | (apply tsum_congr; rintro ⟨i,c⟩; cases i <;> rfl)
  · intro i
    change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A E.e1) i ≤ _
    calc
      _=actualOldNativeColorPathRowPrice432 N1 i:=tsum_congr (he1 i)
      _≤_:=by
        convert hN1.1 i using 1 <;> first | rfl | (apply tsum_congr; intro j; rcases i with ⟨i,c⟩; cases i <;> rfl)
  · intro j
    change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A E.e1) j ≤ _
    calc
      _=actualOldNativeColorPathColPrice432 N1 j:=tsum_congr (fun i=>he1 i j)
      _≤_:=by
        convert hN1.2 j using 1 <;> first | rfl | (apply tsum_congr; rintro ⟨i,c⟩; cases i <;> rfl)
  · intro i
    change actualOldNativeColorPathRowPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) i ≤ _
    calc
      _=actualOldNativeColorPathRowPrice432 N2 i:=tsum_congr (he2 i)
      _≤_:=by
        convert hN2.1 i using 1 <;> first | rfl | (apply tsum_congr; intro j; rcases i with ⟨i,c⟩; cases i <;> rfl)
  · intro j
    change actualOldNativeColorPathColPrice432 (actualNativePathEnvelopePriceBank432 A E.e2) j ≤ _
    calc
      _=actualOldNativeColorPathColPrice432 N2 j:=tsum_congr (fun i=>he2 i j)
      _≤_:=by
        convert hN2.2 j using 1 <;> first | rfl | (apply tsum_congr; rintro ⟨i,c⟩; cases i <;> rfl)
#print axioms actualNativeAGEnvelopeBudget432

end
end Step17Source.Occupied.Marked
