import PaperStep13DependentAnchorLabels
import PaperStep13DependentLocalReturn

/-! Bind literal completed physical labelled arrays to the output
map's actual type. The continuous read/lift is part of the actual
coefficient registration, not a new choice of output or correction.
The same support-labelled terms supply bound and holomorphic curves. -/
noncomputable section
open Set
namespace Paper.Step13PhysicalLabelPresentation
open Paper.Step13DependentAnchorLabels
variable {A V O I:Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype O] [Nonempty O]
  {E:O→Type*} [∀ o,NormedAddCommGroup (E o)] [∀ o,NormedSpace ℂ (E o)]
  [∀ o,CompleteSpace (E o)] {D:Set A}

/-- All physical label support and owner decisions have already
been included in this very list. The actual output is exactly its
sum read in the actual state type on the actual admitted domain. -/
structure Presentation (I:Type*) (F:A→V) where
  term : I→A→(∀ o,E o)
  cap : ℝ
  lift : (∀ o,E o)→L[ℂ]V
  same : ∀ x∈D,F x=lift (∑' i,term i x)
  budget : ∀ x∈D,∀ o,∀ s:Finset I,∑ i∈s,‖term i x o‖≤cap
  analytic : ∀ i {U:Set ℂ},IsOpen U→∀ {v:ℂ→A},DifferentiableOn ℂ v U→MapsTo v U D→
    DifferentiableOn ℂ (fun z=>term i (v z)) U

theorem actual_bound {F:A→V} (P:Presentation (E:=E) (D:=D) I F) (x:A) (hx:x∈D):
    ‖F x‖≤‖P.lift‖*P.cap:=by
  rw [P.same x hx]
  exact (P.lift.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (label_bound (anchor_budget (P.budget x hx))) (norm_nonneg _))

theorem actual_curve {F:A→V} (P:Presentation (E:=E) (D:=D) I F)
    {U:Set ℂ} (ho:IsOpen U) {v:ℂ→A} (hv:DifferentiableOn ℂ v U) (hm:MapsTo v U D):
    DifferentiableOn ℂ (fun z=>F (v z)) U:=by
  have h:=anchor_label_holomorphic (E:=E) ho (a:=fun i z=>P.term i (v z))
    (fun i=>P.analytic i ho hv hm) (fun z hz=>P.budget (v z) (hm hz))
  have h':DifferentiableOn ℂ (fun z=>P.lift (∑' i,P.term i (v z))) U:=
    P.lift.differentiable.comp_differentiableOn h
  exact h'.congr (fun z hz=>P.same (v z) (hm hz))

/-- Norm and invariant reentry on the same local output, rather than
assuming a holomorphic whole history. -/
theorem actual_room {F:A→V} (P:Presentation (E:=E) (D:=D) I F)
    (B:Set V) (M:ℝ) (hB:MapsTo F D B) (hM:‖P.lift‖*P.cap≤M):
    MapsTo F D {v|v∈B ∧ ‖v‖≤M}:=by
  intro x hx
  exact ⟨hB hx,(actual_bound P x hx).trans hM⟩

end Paper.Step13PhysicalLabelPresentation
#print axioms Paper.Step13PhysicalLabelPresentation.actual_bound
#print axioms Paper.Step13PhysicalLabelPresentation.actual_curve
#print axioms Paper.Step13PhysicalLabelPresentation.actual_room
