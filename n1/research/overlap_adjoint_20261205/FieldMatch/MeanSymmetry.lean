import ProbeActions
import XuGap.DirectionalMatch

/-!
# Symmetry before the finite part

A tested symmetry may have an ordinary vanishing error. Neither the
truncated field nor its individual coefficients need to converge.
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5200

variable {I V : Type*} [AddCommGroup V] [Module ℂ V] {P : Separated I V}
    (fp : FinitePart) (r : Module.End ℂ V) (a : ℂ)

def tested_weight (P : Separated I V) (r : Module.End ℂ V) (a : ℂ) (x : ℝ → V) :=
  ∀ j, Tendsto (fun t => P.eval j ((r - a • 1) (x t))) atTop (𝓝 0)

theorem part_weight (W : AngularWord P Unit) (h : tested_weight P r a (W.localSum ())) :
    r (W.part fp ()) = a • W.part fp () := by
  apply sub_eq_zero.mp
  change (r - a • 1) (W.part fp ()) = 0
  apply P.detects
  intro j
  rw [map_zero]
  exact (W.local_value fp ((P.eval j).comp (r - a • 1)) ()).unique (fp.of_limit (h j))

def local_component (W : Fin 2 → AngularWord P Unit) (u : Fin 2 → ℂ) (t : ℝ) :=
  ∑ i, u i • (W i).localSum () t

theorem component_weight (W : Fin 2 → AngularWord P Unit) (u : Fin 2 → ℂ)
    (h : tested_weight P r a (local_component W u)) :
    r (meanComponent fp W u) = a • meanComponent fp W u := by
  apply sub_eq_zero.mp
  change (r - a • 1) (meanComponent fp W u) = 0
  apply P.detects
  intro j
  let l := (P.eval j).comp (r - a • 1)
  rw [map_zero]
  change l (meanComponent fp W u) = 0
  have e := fp.sum Finset.univ (fun i t => u i • l ((W i).localSum () t))
    (fun i => u i • l ((W i).part fp ())) (fun i => ((W i).local_value fp l ()).smul (u i))
  have b : Tendsto (fun t => l (local_component W u t)) atTop (𝓝 0) := h j
  simp only [meanComponent,local_component,map_sum,map_smul] at b ⊢
  exact e.unique (fp.of_limit b)

theorem component_odd (W : Fin 2 → AngularWord P Unit) (u : Fin 2 → ℂ)
    (h : ∀ i k, r ((W i).field () k) = -(W i).field () k) :
    r (meanComponent fp W u) = -meanComponent fp W u := by
  simp only [meanComponent,AngularWord.part,map_sum,map_smul,h,smul_neg,Finset.sum_neg_distrib]

#print axioms XuGap.EnergyUnits.part_weight
#print axioms XuGap.EnergyUnits.component_weight
#print axioms XuGap.EnergyUnits.component_odd
end EnergyUnits
end XuGap
