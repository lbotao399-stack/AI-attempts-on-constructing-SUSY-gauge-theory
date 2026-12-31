import OriginalActualWickGeneratedBase851

/-! A single actual generated Wick path assignment depends only
on its OWN chosen open/pair coefficients, not the rest of the
whole finite path bank. This is the exact local functional
receiver for complete physical read union and unused Gaussian
completions. No use of a final signed output norm. -/
namespace XuGap.ActualWickGeneratedBase851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851
 ActualWickRecordDecoration851 ActualRecordPathAssignments851
 ActualSignedWickAssignmentRead851 ActualOrderedPathProduct851
 ActualExteriorCoefficientRead851 XuGap.MagneticGrid
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]

def actualAssignedCoeffAgree432
    (a a':∀i,O i→ℂ)(c c':∀i j,P i j→ℂ)(i:Fin n):
    SlotChoice (O:=O) (P:=P) i→Prop
  | .inl p=>a i p=a' i p
  | .inr (.inl p)=>c i p.1 p.2=c' i p.1 p.2
  | .inr (.inr _)=>True

theorem actualAssignedTrueKernelReadEq432
    (a a':∀i,O i→ℂ)(c c':∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(i:Fin n)
    (d:SlotChoice (O:=O) (P:=P) i)
    (hd:actualAssignedCoeffAgree432 a a' c c' i d):
    assignedTrueKernel a c target h i d=
      assignedTrueKernel a' c' target h i d:=by
  rcases d with p|p
  · change a i p=a' i p at hd
    simp [assignedTrueKernel,hd]
  · rcases p with p|p
    · change c i p.1 p.2=c' i p.1 p.2 at hd
      simp [assignedTrueKernel,hd]
    · rfl

/-- Match/record signs are fixed by actual structural assignment,
so even unmatched records use the same mask; all actual
chosen kernels agree before the signed product and output. -/
theorem actualGeneratedPayloadAssignedReadEq432
    (a a':∀i,O i→ℂ)(c c':∀i j,P i j→ℂ)
    (target:∀i,O i→Out)(h:ℝ)(out:Finset Out)
    (d:∀i,SlotChoice (O:=O) (P:=P) i)
    (hd:∀i,actualAssignedCoeffAgree432 a a' c c' i (d i)):
    generatedActualPayload a c target h out d=
      generatedActualPayload a' c' target h out d:=by
  classical
  unfold generatedActualPayload
  apply Finset.sum_congr rfl
  intro t ht
  unfold actualRecordPathRead
  apply congrArg (fun F=>actualOutputCoefficient out (t.sign • F))
  apply congrArg (actualOrderedProduct n)
  funext i
  unfold markedSlotValue
  rw [actualAssignedTrueKernelReadEq432 a a' c c' target h i (d i) (hd i)]

end
end XuGap.ActualWickGeneratedBase851
#print axioms XuGap.ActualWickGeneratedBase851.actualGeneratedPayloadAssignedReadEq432
