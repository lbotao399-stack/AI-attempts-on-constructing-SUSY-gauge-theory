import TreePaths.Measurable

/-! Split the literal link measure into the original selected links and their complement. The slice inserts the identity exactly at the selected links. -/
namespace XuGap.TreePaths
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open scoped ENNReal
variable {n : ℕ} (E : Finset (Link n))

abbrev retained := {e : Link n // e ∉ E}

def fill (t : E → SU2) (v : retained E → SU2) : Config n :=
  fun e => if he : e ∈ E then t ⟨e,he⟩ else v ⟨e,he⟩

def slice (v : retained E → SU2) : Config n := fill E 1 v

def separate (U : Config n) : (E → SU2) × (retained E → SU2) :=
  (fun e => U e.val,fun e => U e.val)

theorem split :
    MeasurePreserving (separate E) (linkMeasure n) ((haar E).prod (haar (retained E))) := by
  convert measurePreserving_piEquivPiSubtypeProd (fun _ : Link n => gaugeHaar) (fun e => e ∈ E) using 1
  · rfl
  · rfl
  · unfold haar
    congr 2
    exact Subsingleton.elim _ _

theorem fill_split (U : Config n) :
    fill E (separate E U).1 (separate E U).2 = U := by
  funext e
  simp [fill,separate]

theorem fill_measurable : Measurable (Function.uncurry (fill E)) := by
  apply measurable_pi_lambda
  intro e
  by_cases he : e ∈ E
  · simp only [Function.uncurry,fill,dif_pos he]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [Function.uncurry,fill,dif_neg he]
    exact (measurable_pi_apply _).comp measurable_snd

theorem slice_measurable : Measurable (slice E) :=
  (fill_measurable E).comp (measurable_const.prodMk measurable_id)

end
end XuGap.TreePaths
#print axioms XuGap.TreePaths.retained
#print axioms XuGap.TreePaths.fill
#print axioms XuGap.TreePaths.slice
#print axioms XuGap.TreePaths.separate
#print axioms XuGap.TreePaths.split
#print axioms XuGap.TreePaths.fill_split
#print axioms XuGap.TreePaths.fill_measurable
#print axioms XuGap.TreePaths.slice_measurable
