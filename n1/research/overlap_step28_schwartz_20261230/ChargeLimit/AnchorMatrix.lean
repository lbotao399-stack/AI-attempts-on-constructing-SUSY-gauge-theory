import ChargeLimit.AnchorGram
import ChargeLimit.AnchorGrowth

/-! Exact mixed-quadratic representation of each of the three scalar readings. No realization of the input list is required. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Realization
variable {T : QuantumTheory} {B : TestFamily} {m m' : Word → ℂ}

namespace Port
variable (p : Port B) (W : SectorBase T) (V : Kinematics T)

def left (z y : ℂ) := actL z y p.a.2.2 p.a.1 (.bilinear true) p.a.2.1
def right (z y : ℂ) := actR z y p.a.2.2 p.a.1 (.bilinear true) p.a.2.1

lemma left_form (x : Fit) :
    p.left (x 0) (x 1) = form ![p.left 1 0,p.left 0 1,0] x := by
  simp [form,Fin.sum_univ_three,left]
  exact left_row ..

lemma right_form (x : Fit) :
    p.right (x 0) (x 1) = form ![p.right 1 0,p.right 0 1,0] (star x) := by
  simp [form,Fin.sum_univ_three,right]
  exact right_row ..

lemma flux_form (x : Fit) :
    p.flux (x 0) (x 1) = form ![p.flux 1 0,p.flux 0 1,0] x := by
  simp [form,Fin.sum_univ_three,flux,Ward.equation,direct_row (x 0) (x 1),
    Finset.sum_add_distrib,Finset.smul_sum]

def negResponse := -(Ward.response 1 p.a.2.2 true p.a.2.1 (ket []))

lemma transformed_form (x : Fit) :
    transformed p x = form ![p.left 1 0,p.left 0 1,p.negResponse] x := by
  change p.left (x 0) (x 1) - Ward.response (x 2) p.a.2.2 true p.a.2.1 (ket []) = _
  rw [p.left_form x]
  simp [form,Fin.sum_univ_three,negResponse,Ward.response,sub_eq_add_neg]

theorem mixed (m : Word → ℂ) (i : Fin 3) : Quadratic (atFit m (p.probe i)) := by
  fin_cases i
  · change Quadratic (fun x : Fit =>
      ((GNS.gram (entry m) (p.flux (x 0) (x 1)) (p.flux (x 0) (x 1))).re:ℂ))
    simp only [p.flux_form]
    exact (quadratic_gram _ _).real
  · change Quadratic (fun x : Fit =>
      ((GNS.gram (entry m) (transformed p x) (transformed p x)).re:ℂ))
    simp only [p.transformed_form]
    exact (quadratic_gram _ _).real
  change Quadratic (fun x => atFit m (p.probe 2) x)
  simp only [p.kinetic_eq]
  apply Quadratic.sub _ (Quadratic.const _)
  change Quadratic (fun x : Fit =>
    GNS.gram (entry m) (p.right (x 0) (x 1)) (p.right (x 0) (x 1)) +
      GNS.gram (entry m) (p.left (x 0) (x 1)) (p.left (x 0) (x 1)))
  simp only [p.right_form,p.left_form]
  exact (quadratic_star _ _).add (quadratic_gram _ _)

end Port

end ChargeLimit.Stability
