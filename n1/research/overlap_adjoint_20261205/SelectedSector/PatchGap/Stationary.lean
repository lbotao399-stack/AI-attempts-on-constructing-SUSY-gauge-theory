import PatchGap.Variation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Reverse order pairing makes the two endpoint contributions equal after summation. A vanishing first variation of the actual normalized energy therefore gives the rooted equation. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

variable {M : Pairs S} {h : S → SU2}

theorem stationary (p : paired M) (m : minimal M h) (i : S) (c : Fin 3) :
    ∑ y, coord c (dressed M h i y) = 0 := by
  classical
  letI : Nonempty S := ⟨i⟩
  have hn : (Fintype.card S : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have d := (HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun y _ => energy_pair M h c i x y).div_const
      ((Fintype.card S:ℝ)^2)
  have a : IsLocalMin (fun t => energy M (changeFrame h i c t)) 0 := by
    apply Eventually.of_forall
    intro t
    change energy _ _ ≤ energy _ _
    rw [frame_zero]
    exact m _
  have e := a.hasDerivAt_eq_zero d
  have b := (div_eq_zero_iff.mp e).resolve_right (pow_ne_zero _ hn)
  have r (x : S) : coord c (dressed M h x i) = -coord c (dressed M h i x) := by
    rw [reverse_pair h p i x,coord_star]
  simp only [Finset.sum_sub_distrib] at b
  rw [Finset.sum_comm] at b
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,r,Finset.sum_neg_distrib] at b
  linarith

theorem root_stationary (r : S) {v : Slice S} (hr : v r = 0)
    (p : paired M) (m : minimal M (HeldChart.link ∘ v)) :
    eqn r (M,v) = 0 := by
  funext x c
  simp [eqn,hr,Finset.sum_sub_distrib,stationary p m]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.stationary
#print axioms XuGap.PatchGap.root_stationary
