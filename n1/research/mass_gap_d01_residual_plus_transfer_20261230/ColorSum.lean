import MassLift.Cycle

/-! An exact projection onto the color singlets in weight at most six. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
open scoped ContDiff

def colorCycleMap : Raw →ₗ[ℂ] Raw := (turn cycleColor).toLinearMap

def twelve : Raw →ₗ[ℂ] Raw := four + (colorCycleMap ∘ₗ four) + (colorCycleMap ∘ₗ colorCycleMap ∘ₗ four)

theorem twelve_apply (P : Raw) :
    twelve P = four P + turn cycleColor (four P) + turn cycleColor (turn cycleColor (four P)) :=
  rfl

theorem twelve_invariant {n : ℕ} {P : Raw} (hp : P ∈ polyDim n) :
    twelve P = (12 : ℂ) • P := by
  rw [twelve_apply,four_invariant hp,map_smul,hp.2,map_smul,hp.2]
  module

theorem twelve_diagonal (α β : Fin 4) (a : Fin 3) :
    twelve (word [(.gluino [] α,a),(.gluino [] β,a)]) = (4 : ℂ) • singletRaw α β := by
  rw [twelve_apply,equal_color,if_pos rfl]
  let f := fun c : Fin 3 => FreeAlgebra.ι ℂ (Letter.gluino [] α,c) *
    FreeAlgebra.ι ℂ (Letter.gluino [] β,c)
  have e : f a + f (a+1) + f (a+1+1) = ∑ c, f c := by
    calc
      _ = ∑ c : Fin 3, f (a+c) := by
        rw [Fin.sum_univ_three, add_zero, add_assoc a, one_add_one_eq_two]
      _ = _ := Equiv.sum_comp (Equiv.addLeft a) f
  simp only [map_smul, singletRaw,word,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,map_mul,advance,← smul_add]
  exact congrArg ((4 : ℂ) • ·) e

theorem twelve_off {α β : Fin 4} {a b : Fin 3} (ne : a ≠ b) :
    twelve (word [(.gluino [] α,a),(.gluino [] β,b)]) = 0 := by
  rw [twelve_apply,equal_color,if_neg ne,map_zero,map_zero,add_zero,add_zero]

def rawPairs : Submodule ℂ Raw :=
  Submodule.span ℂ (Set.range fun i : Fin 4 × Fin 4 => singletRaw i.1 i.2)

theorem twelve_pairs {P : Raw} (hp : P ∈ rawDim 6) : twelve P ∈ rawPairs := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add]; exact add_mem hi hj
  | smul _ _ _ hi => rw [map_smul]; exact Submodule.smul_mem _ _ hi
  | mem x hx =>
    obtain ⟨w, hw, hn, rfl⟩ := hx
    match w, hw, hn with
    | [(x, a)], _, _ => simp [twelve_apply,four_singleton]
    | (x, a) :: (y, b) :: l, _, hn =>
      have hx := x.three_le
      have hy := y.three_le
      simp only [wordWeight, List.map_cons, List.sum_cons] at hn
      have he : l = [] := List.length_eq_zero_iff.1
        ((length_le_weight l).trans (by unfold wordWeight; omega) |>.antisymm (Nat.zero_le _))
      obtain ⟨α, rfl⟩ := minimal x (by omega)
      obtain ⟨β, rfl⟩ := minimal y (by omega)
      rw [he]
      by_cases e : a = b
      · rw [e,twelve_diagonal]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(α,β), rfl⟩)
      · rw [twelve_off e]
        exact zero_mem _

theorem invariant_pairs : polyDim 6 = rawPairs := by
  apply le_antisymm
  · intro P hp
    have h := twelve_pairs hp.1
    rw [twelve_invariant hp] at h
    simpa only [inv_smul_smul₀ (by norm_num : (12 : ℂ) ≠ 0)] using
      Submodule.smul_mem rawPairs (12 : ℂ)⁻¹ h
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨α,β⟩,rfl⟩
    exact singletRaw_mem _ _

#print axioms MassLift.colorCycleMap
#print axioms MassLift.twelve
#print axioms MassLift.twelve_apply
#print axioms MassLift.twelve_invariant
#print axioms MassLift.twelve_diagonal
#print axioms MassLift.twelve_off
#print axioms MassLift.rawPairs
#print axioms MassLift.twelve_pairs
#print axioms MassLift.invariant_pairs

end MassLift
end
