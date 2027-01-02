import ActualEvenArith
import ActualEvenCanonicalReads
import ActualEvenFilmPhaseSplit
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.Rate
open Function Finset Lattice RG Skye Scree Beau Vow Ione
open YM.CF.Scree.EvenSource
open scoped BigOperators Classical
variable {n:Side}{P:BudgetPoint}{h a:ℝ}{j L:ℕ}{I:Interest n}
variable {F:Corr n}
def neutralCorr (F:Corr n):Corr n :=
  (fun i V=>phasePlus (F.1 i V),fun i V=>phasePlus (F.2 i V))
def chargedCorr (F:Corr n):Corr n :=
  (fun i V=>phaseMinus (F.1 i V),fun i V=>phaseMinus (F.2 i V))
lemma corrPhaseDecompose (F:Corr n):neutralCorr F+chargedCorr F=F:=by
  apply Prod.ext <;> funext i V <;> exact phase_decompose _
lemma neutralIonic (T:Ionic P L F.1):Ionic P L (neutralCorr F).1:=by
  intro X hx hs
  have e(V:Pane n): Beau.pot ∅ (phasePlus (F.1 X V))=Beau.pot ∅ (F.1 X V):=by
    change crumb (phasePlus (F.1 X V)).val ∅=crumb (F.1 X V).val ∅
    rw [plus_crumb]; simp [phaseWeight]
  refine ⟨(e 1).trans (T X hx hs).1,?_⟩
  intro x y hx' hy'
  have eq:Beau.pot ∅ ∘ (neutralCorr F).1 X ∘ RG.increment 1=
      Beau.pot ∅ ∘ F.1 X ∘ RG.increment 1:=funext fun u=>e _
  rw [eq]
  exact (T X hx hs).2 x y hx' hy'
lemma projectNeutralCharged (T:EvenCharged P I j L h a F)(hh:0≤h):
    Charged P I j L h a (neutralCorr F):=by
  refine ⟨⟨T.inc.projectNeutral hh,T.dark.projectNeutral hh⟩,neutralIonic T.dawn,?_⟩
  exact (EvenSource.warpReadNeutral F.1 (treeΘ P L) j I.M).2 T.warp
end YM.CF.Py.Rate
