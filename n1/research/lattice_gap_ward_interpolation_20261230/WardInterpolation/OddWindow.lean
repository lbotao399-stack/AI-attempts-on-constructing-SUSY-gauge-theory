import WardInterpolation.SixToSeven
import LatticeDag.Symmetry

/-! Identify the odd output subspace through doubled weight seven.
The 24-dimensional budget counts only undifferentiated curvature-gluino
singlets. No matrix of physical current coefficients is prescribed. -/

noncomputable section
namespace WardWeights
open LatticeGap LatticeDag MassLift LatticeGap.FilledWeightSevenHalves
open LatticeDag.Symmetry Module WardInterpolation
set_option maxHeartbeats 850000
set_option maxRecDepth 4500

theorem even_singlet (α β : Fin 4) : lpar (singlet α β) = singlet α β := by
  apply Subtype.ext
  rw [lpar_mk (singlet α β) (singletRaw α β) rfl]
  change classicalZero.mkQ (par (singletRaw α β)) = classicalZero.mkQ (singletRaw α β)
  apply congrArg classicalZero.mkQ
  rw [singletRaw, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [par_word]
  norm_num [List.countP_cons, Exchange.isGluino]

theorem even_six (V : Third) : lpar V.val = V.val := by
  have h : pairSpan ≤ LinearMap.ker ((lpar - LinearMap.id).comp (Label.dim 6).subtype) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    exact sub_eq_zero.mpr (even_singlet p.val.1 p.val.2)
  exact sub_eq_zero.mp (show lpar V.val - V.val = 0 from
    h (show V ∈ pairSpan by rw [spin_span]; trivial))

theorem odd_current (q : CurrentIndex) : lpar (currentLabel q) = -currentLabel q := by
  apply Subtype.ext
  rw [lpar_mk (currentLabel q) (currentRaw q) rfl]
  change classicalZero.mkQ (par (currentRaw q)) = -classicalZero.mkQ (currentRaw q)
  rw [← map_neg]
  apply congrArg classicalZero.mkQ
  rw [currentRaw, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pairRaw, par_word]
  norm_num [List.countP_cons, Exchange.isGluino]

def mix : (CurrentIndex → ℂ) →ₗ[ℂ] Label := Fintype.linearCombination ℂ currentLabel

theorem split_assemble (z : Coeffs) : assemble z = z.1.val + mix z.2 := rfl

theorem mix_odd (c : CurrentIndex → ℂ) : lpar (mix c) = -mix c := by
  rw [mix, Fintype.linearCombination_apply, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, odd_current, smul_neg]

theorem mix_injective : Function.Injective mix := by
  intro c d e
  have he : assemble (0,c) = assemble (0,d) := by
    change (0 : Third).val + mix c = (0 : Third).val + mix d
    rw [e]
  exact congrArg Prod.snd (assemble_injective he)

abbrev oddOutputs := LinearMap.range mix

theorem mix_mem (c : CurrentIndex → ℂ) : mix c ∈ Label.dim 7 := by
  have h := assemble_mem (0,c)
  simpa only [split_assemble, Submodule.coe_zero, zero_add] using h

theorem project_mem {y : Label} (hy : y ∈ Label.dim 7) :
    (1 / 2 : ℂ) • (y - lpar y) ∈ oddOutputs := by
  obtain ⟨z, rfl⟩ := assemble_onto y hy
  refine ⟨z.2, ?_⟩
  rw [split_assemble, map_add, even_six, mix_odd]
  module

theorem odd_exact (y : Label) :
    y ∈ oddOutputs ↔ y ∈ Label.dim 7 ∧ lpar y = -y := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨mix_mem c, mix_odd c⟩
  · rintro ⟨hy, e⟩
    have h := project_mem hy
    rw [e, sub_neg_eq_add, ← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀
      (by norm_num : (2 : ℂ) ≠ 0), one_smul] at h
    exact h

theorem twenty_four : finrank ℂ ↥oddOutputs = 24 := by
  have equiv := LinearEquiv.ofInjective mix mix_injective
  rw [← equiv.finrank_eq, finrank_pi, current_count]

theorem at_most_25 {I : Type*} (A : Observations Label I) :
    budget A oddOutputs ≤ 25 := by
  have h := budget_le A oddOutputs
  rw [twenty_four] at h
  exact h

end WardWeights
end
