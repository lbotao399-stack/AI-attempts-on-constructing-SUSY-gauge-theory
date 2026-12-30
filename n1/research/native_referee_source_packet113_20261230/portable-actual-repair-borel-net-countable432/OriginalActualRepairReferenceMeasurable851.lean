import OriginalActualRepairReferenceSchedule851
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp

/-! Actual compact native SU2 fitting predicate is closed in raw
link coordinates, via compact finite frame space. Finite candidate
boundary comparisons are closed; first-passing net is Borel. This
is a fixed actual instruction record, no derivative of its choice. -/
namespace XuGap.ActualRepairReferenceMeasurable851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeCurvatureChord851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
open Set
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}

theorem chordContinuous:Continuous chord:=by
  unfold chord traceReal fundamental ActualSU2HaarU01.mat
  fun_prop

theorem fitClosed (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(a:ℝ):
    IsClosed {x:Config n×(Site n→SU2) | fit C x.1 c x.2 a}:=by
  let E:={e:Link n // e∈C.closure c}
  have hset:{x:Config n×(Site n→SU2) | fit C x.1 c x.2 a} =
    ⋂ e:E,{x:Config n×(Site n→SU2) |
      chord (x.2 e.val.1 * x.1 e.val * (x.2 (advance e.val.1 e.val.2))⁻¹)≤a}:=by
    ext x
    simp [fit,E]
  rw [hset]
  apply isClosed_iInter
  intro e
  apply isClosed_le _ continuous_const
  apply chordContinuous.comp
  fun_prop

theorem passesClosed (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(a:ℝ):
    IsClosed {U:Config n | passes C U c a}:=by
  have hset:{U:Config n | passes C U c a}=
      Prod.fst '' {x:Config n×(Site n→SU2) | fit C x.1 c x.2 a}:=by
    ext U
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨(U,g),hg,rfl⟩
    · rintro ⟨⟨V,g⟩,hf,rfl⟩
      exact ⟨g,hf⟩
  rw [hset]
  exact isClosedMap_fst_of_compactSpace _ (fitClosed C c a)

theorem boundaryClosed (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(a:ℝ)(f:Site n→SU2):
    IsClosed {U:Config n | boundaryFit C U c f a}:=by
  let E:={e:Link n // e∈C.closure c ∧ C.owns e≠c}
  have hset:{U:Config n | boundaryFit C U c f a} =
      ⋂ e:E,{U:Config n|chord (f e.val.1 * U e.val * (f (advance e.val.1 e.val.2))⁻¹)≤a}:=by
    ext U
    simp [boundaryFit,E]
  rw [hset]
  apply isClosed_iInter
  intro e
  apply isClosed_le _ continuous_const
  apply chordContinuous.comp
  fun_prop

theorem firstFitMeasurable (C:CellComplex (n:=n) (Cell:=Cell))(c:Cell)(R:ℝ)
    (l:List (Site n→SU2)):
    Measurable (fun U:Config n=>firstFit C U c R l):=by
  classical
  induction l with
  | nil=>exact measurable_const
  | cons f l ih=>
    change Measurable (fun U:Config n=>@ite _ (boundaryFit C U c f R)
      (Classical.propDecidable _) f (firstFit C U c R l))
    exact measurable_const.piecewise (boundaryClosed C c R f).measurableSet ih

end
end XuGap.ActualRepairReferenceMeasurable851
#print axioms XuGap.ActualRepairReferenceMeasurable851.fitClosed
#print axioms XuGap.ActualRepairReferenceMeasurable851.passesClosed
#print axioms XuGap.ActualRepairReferenceMeasurable851.firstFitMeasurable
