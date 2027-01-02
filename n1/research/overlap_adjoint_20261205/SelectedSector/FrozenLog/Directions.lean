import FrozenLog.Physical

/-! Evaluate the ordered derivative on separate scalar parameters. The two lists have a common order, with zero directions at missing occurrences. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {j : ℕ} {c D t : ℝ}

def step (v : Fin j → Fin 3 → ℝ) (i : Fin j) :
    (Fin j → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj i).smulRight (v i)

theorem step_bound {v : Fin j → Fin 3 → ℝ}
    (hd : 0 ≤ D) (le : ∀ i, ‖v i‖ ≤ D) :
    ∀ L ∈ (List.finRange j).map (step v), ‖L‖ ≤ D := by
  intro L h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  refine ContinuousLinearMap.opNorm_le_bound _ hd fun z => ?_
  change ‖z i • v i‖ ≤ _
  rw [norm_smul,mul_comm D]
  exact mul_le_mul (norm_le_pi_norm z i) (le i) (norm_nonneg _) (norm_nonneg _)

def orderedLeft (v : Fin j → Fin 3 → ℝ) (g : SU2) :=
  successive ((List.finRange j).map (step v)) g 1

theorem directions (p : Profile) (g h : SU2) (hc : 0 < c) (ht : 0 < t) (lt : t ≤ 1)
    {v w : Fin j → Fin 3 → ℝ} (hd : 0 ≤ D)
    (a : ∀ i, ‖v i‖ ≤ D) (b : ∀ i, ‖w i‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (fun y =>
      relative p c t (orderedLeft v g y) (orderedLeft w h y)) 0
      (fun i => Pi.single i (1:ℝ))‖ ≤
      ((slope j*orderedRate j D)^j * cost p j hc) * t ^ (1 - (j:ℤ)) := by
  have z (i : Fin j) : ‖(Pi.single i (1:ℝ) : Fin j → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    by_cases e : k = i <;> simp [e]
  refine (ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _ z).trans ?_
  rw [Finset.prod_const_one,mul_one]
  exact ordered _ g _ h p hc ht lt hd (step_bound hd a) (step_bound hd b)
    (by simp) (by simp) j le_rfl

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.step
#print axioms XuGap.FrozenLog.step_bound
#print axioms XuGap.FrozenLog.orderedLeft
#print axioms XuGap.FrozenLog.directions
