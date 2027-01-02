import TargetThinAnnihilator.Peeling

/-! Absolute masses before normalization. The common auxiliary phase disappears only after taking the absolute value of a full ordered measurement. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def mass (β : ℝ) (c : SU2 → ℝ) (Y : Joint N) :=
  ∫ U, ‖fused β c U Y‖ ∂gaugeMeasure (N*2)

def mixed (β : ℝ) (c : SU2 → ℝ) (P w : List (Component N)) :=
  mass β c (preRaw P (centers w))

theorem plain (P : List (Component N)) :
    mixed β c P [] = variation β c (fun _ => word P) := by
  simp only [mixed, centers, List.map_nil, List.prod_nil, mass, fused_raw, variation]

theorem phased (w : List (Component N)) :
    mixed β c [] w =
      variation β c (fun _ => foldAux (charge N) (w.map X).prod) := by
  simp only [mixed, preRaw, word, List.map_nil, List.prod_nil, map_one, one_mul,
    variation, mass, ← fused_density]
  simp only [phase, map_smul, smul_eq_mul, norm_mul, norm_pow,
    norm_neg, Complex.norm_I, one_pow, one_mul]

theorem reduce_cost (hc : IsCutoff c) (P w : List (Component N)) (i : Component N) :
    mixed β c (P ++ [i]) w ≤ mixed β c P (i :: w) +
      mass β c (preRaw P (deriv (Sum.inl (partner i)) (centers w))) := by
  unfold mixed mass
  rw [← integral_add (fused_integrable hc β _).norm (fused_integrable hc β _).norm]
  refine integral_mono (fused_integrable hc β _).norm
    ((fused_integrable hc β _).norm.add (fused_integrable hc β _).norm) fun U => ?_
  change ‖fused β c U _‖ ≤ ‖fused β c U _‖ + ‖fused β c U _‖
  rw [peel_end]
  exact (norm_sub_le _ _).trans (by rw [norm_mul, edgePhase_norm, one_mul])

theorem no_cost (P w : List (Component N)) (i : Component N) (h : partner i ∉ w) :
    mixed β c (P ++ [i]) w = mixed β c P (i::w) := by
  unfold mixed mass
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  dsimp only
  rw [peel_end, centers_absent h]
  simp [preRaw]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.mass
#print axioms TargetThinAnnihilator.mixed
#print axioms TargetThinAnnihilator.plain
#print axioms TargetThinAnnihilator.phased
#print axioms TargetThinAnnihilator.reduce_cost
#print axioms TargetThinAnnihilator.no_cost
