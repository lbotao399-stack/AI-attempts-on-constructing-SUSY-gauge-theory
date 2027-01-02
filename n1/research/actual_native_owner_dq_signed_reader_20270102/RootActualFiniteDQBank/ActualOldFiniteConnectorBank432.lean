import ActualOldNativeRawQLocalComplete432
import ActualProtectedRecordGeometryCore432
import ActualOldCompactNormalizedDQBound432
/-! Actual protected connector mean in a finite draw bank of the three
signed path matrix values. No physical period enters the ambient bank.
Root/frame exponentials and the entire original J-fold weighting remain
literal. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
abbrev ActualOldFiniteConnectorBank432(L J:ℕ):Type:=
  ActualFirstVariableOffsetChoice L J→Fin 3→Fin 2→Fin 2→ℂ
local notation "P" => ActualOldFiniteConnectorBank432 L J
local notation "Z" => FrameVec I
local notation "F" => P×(Z×Z)
def actualOldFiniteConnectorSample432(B:P)(zL zR:Z)(r0:I)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J):Mat2:=
  actualFrameExp (fun c=>-zL (r0,c))*actualFrameExp (fun c=>zL (member d,c))*
    Matrix.of (B d 0)*Matrix.of (B d 1)*Matrix.of (B d 2)*
    actualFrameExp (fun c=>-zR (member d,c))*actualFrameExp (fun c=>zR (r0,c))

def actualOldFiniteConnectorMean432(B:P)(zL zR:Z)(r0:I)
    (member:ActualFirstVariableOffsetChoice L J→I):Mat2:=
  (1/(L:ℂ)^(4*J)) • ∑d:ActualFirstVariableOffsetChoice L J,
    actualOldFiniteConnectorSample432 B zL zR r0 member d

theorem actualOldFiniteConnectorSampleEntrySmooth432(r0:I)(member:ActualFirstVariableOffsetChoice L J→I)
    (d:ActualFirstVariableOffsetChoice L J)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun p:F=>actualOldFiniteConnectorSample432 p.1 p.2.1 p.2.2 r0 member d i j):=by
  unfold actualOldFiniteConnectorSample432
  apply actualOldMatrixEntryProductSmooth432
  · intro i j
    apply actualOldMatrixEntryProductSmooth432
    · intro i j
      apply actualOldMatrixEntryProductSmooth432
      · intro i j
        apply actualOldMatrixEntryProductSmooth432
        · intro i j
          apply actualOldMatrixEntryProductSmooth432
          · intro i j
            apply actualOldMatrixEntryProductSmooth432
            · intro i j
              have h:ContDiff ℝ ⊤ (fun p:F=>fun c:Fin 3=>-p.2.1 (r0,c)):=by fun_prop
              exact (actualFrameExpEntrySmooth432 i j).comp h
            · intro i j
              have h:ContDiff ℝ ⊤ (fun p:F=>fun c:Fin 3=>p.2.1 (member d,c)):=by fun_prop
              exact (actualFrameExpEntrySmooth432 i j).comp h
          · intro i j
            change ContDiff ℝ ⊤ (fun p:F=>p.1 d 0 i j)
            fun_prop
        · intro i j
          change ContDiff ℝ ⊤ (fun p:F=>p.1 d 1 i j)
          fun_prop
      · intro i j
        change ContDiff ℝ ⊤ (fun p:F=>p.1 d 2 i j)
        fun_prop
    · intro i j
      have h:ContDiff ℝ ⊤ (fun p:F=>fun c:Fin 3=>-p.2.2 (member d,c)):=by fun_prop
      exact (actualFrameExpEntrySmooth432 i j).comp h
  · intro i j
    have h:ContDiff ℝ ⊤ (fun p:F=>fun c:Fin 3=>p.2.2 (r0,c)):=by fun_prop
    exact (actualFrameExpEntrySmooth432 i j).comp h

theorem actualOldFiniteConnectorMeanEntrySmooth432(r0:I)(member:ActualFirstVariableOffsetChoice L J→I)(i j:Fin 2):
    ContDiff ℝ ⊤ (fun p:F=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 r0 member i j):=by
  unfold actualOldFiniteConnectorMean432
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro d _
  exact actualOldFiniteConnectorSampleEntrySmooth432 r0 member d i j

def actualOldFiniteConnectorFlatBank432:P:=fun _ _ i j=>(1:Mat2) i j

theorem actualOldFiniteConnectorMeanFlat432(hL:0<L)(r0:I)(member:ActualFirstVariableOffsetChoice L J→I):
    actualOldFiniteConnectorMean432 (actualOldFiniteConnectorFlatBank432 (L:=L) (J:=J)) 0 0 r0 member=1:=by
  unfold actualOldFiniteConnectorMean432
  have hsample:∀d:ActualFirstVariableOffsetChoice L J,
      actualOldFiniteConnectorSample432 actualOldFiniteConnectorFlatBank432 0 0 r0 member d=1:=by
    intro d
    simp [actualOldFiniteConnectorSample432,actualOldFiniteConnectorFlatBank432,actualFrameExpAtZero432,
      show (fun _:Fin 3=>(0:ℝ))=0 from rfl]
    change (1:Mat2)*1*1=1
    simp
  simp_rw [hsample]
  rw [Finset.sum_const,Finset.card_univ]
  have hc:Fintype.card (ActualFirstVariableOffsetChoice L J)=L^(4*J):=by
    simp [ActualFirstVariableOffsetChoice,Fintype.card_fun,pow_mul]
  rw [hc]
  have hh:(L:ℂ)≠0:=by exact_mod_cast Nat.ne_of_gt hL
  rw [←Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  push_cast
  rw [one_div,inv_mul_cancel₀ (pow_ne_zero _ hh),one_smul]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorMeanEntrySmooth432
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorMeanFlat432
