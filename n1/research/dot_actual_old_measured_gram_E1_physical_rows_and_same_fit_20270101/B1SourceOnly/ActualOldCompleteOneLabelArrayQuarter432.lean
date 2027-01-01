import ActualOldChronologicalScalarExtractionCharge432
import ActualOldPhysicalPolynomialBranchCharge432
import ActualOldFitInvariantReadingKernel432

/-! Complete actual one-label coefficient read, before the original
projected reading map P. The physical charge is the sum on the
actual exterior coefficient basis. No assertion about a single
P_w is used. Every row of the actual emitted bank is retained,
including zero entries and every original flag. -/
noncomputable section
open scoped BigOperators
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked
open XuGap.ActualExteriorCoefficientRead851
namespace WeightTurn

variable {E O:Type*}[Fintype E][LinearOrder E][Fintype O][LinearOrder O]
variable (q:E→ZMod 4)(ch:O→ZMod 4)

def actualOldMarkedOneLabelArray432
    (F:Finset E→CoeffExt (Out:=O))(e:E)(o:Finset O):ℂ:=
  actualOutputCoefficient o (F {e})

theorem actualOldMarkedOneLabelArrayCharge432
    (F:Finset E→CoeffExt (Out:=O))
    (hF:actualOldMarkedBankGrade432 q ch F)(e:E)(o:Finset O)
    (hn:actualOldMarkedOneLabelArray432 F e o≠0):
    ∑i∈o,ch i=q e:=by
  simpa using hF {e} o hn

/-- Each original physical coefficient is read separately from the
same actual complete bank, not by taking a phase eigenspace of its
answer. The physical row roster may record extra field/profile
labels that do not change the exterior charge. -/
variable {I J:Type*}[Fintype I][Fintype J]
def actualOldFiniteQuarter432 (v:I→ZMod 4) : (I→ℂ) →ₗ[ℂ] (I→ℂ) where
  toFun x i:=OrderedIndex.actualOldQuarterCharacter432 (v i)*x i
  map_add' x y:=by ext i;simp [mul_add]
  map_smul' c x:=by ext i;simp [mul_comm,mul_left_comm,mul_assoc]

theorem actualOldCompleteArrayQuarter432
    (T:(I→ℂ)→ₗ[ℂ](J→ℂ))(inCharge:I→ZMod 4)(outCharge:J→ZMod 4)
    (F:J→Finset E→CoeffExt (Out:=O))(e:I→E)(o:J→Finset O)
    (hF:∀j,actualOldMarkedBankGrade432 q ch (F j))
    (he:∀i,q (e i)=inCharge i)
    (ho:∀j,∑k∈o j,ch k=outCharge j)
    (hT:∀x j,T x j=∑i,actualOldMarkedOneLabelArray432 (F j) (e i) (o j)*x i)
    (x:I→ℂ):
    T (actualOldFiniteQuarter432 inCharge x)=
      actualOldFiniteQuarter432 outCharge (T x):=by
  classical
  funext j
  rw [hT]
  change (∑i,actualOldMarkedOneLabelArray432 (F j) (e i) (o j)*
    (OrderedIndex.actualOldQuarterCharacter432 (inCharge i)*x i)) =
    OrderedIndex.actualOldQuarterCharacter432 (outCharge j)*T x j
  rw [hT,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:actualOldMarkedOneLabelArray432 (F j) (e i) (o j)=0
  · simp [h]
  · have hq:=actualOldMarkedOneLabelArrayCharge432 q ch (F j) (hF j) (e i) (o j) h
    rw [he,ho] at hq
    rw [hq]
    ring

/-- Bind the SAME original A_q and D_q to their complete one-label
coefficient arrays. The kernel hypothesis is the complete original
downward-closed projected reading kernel. No matrix inverse is
taken on a separately fitted, averaged, or modified array. -/
theorem actualOldOneLabelSameFitQuarter432
    {R V C:Type*}[AddCommGroup R][Module ℂ R]
    [AddCommGroup V][Module ℂ V][AddCommGroup C][Module ℂ C]
    (P:(J→ℂ)→ₗ[ℂ]R)(D:C→ₗ[ℂ](J→ℂ))(A:V→ₗ[ℂ](J→ℂ))
    (outCharge:J→ZMod 4)(tC:C→ₗ[ℂ]C)(tV:V→ₗ[ℂ]V)
    (hKernel:∀x,P x=0→P (actualOldFiniteQuarter432 outCharge x)=0)
    (hA:∀x,A (tV x)=actualOldFiniteQuarter432 outCharge (A x))
    (hD:∀x,D (tC x)=actualOldFiniteQuarter432 outCharge (D x))
    (e:V→ₗ[ℂ]C)(hFit:∀v,P (D (e v))=P (A v))
    (hInjective:Function.Injective (P.comp D))(v:V):
    tC (e v)=e (tV v):=
  actualOldFitKernelInvariant432 P D A (actualOldFiniteQuarter432 outCharge)
    tC tV hKernel hD hA e hFit hInjective v

end WeightTurn
