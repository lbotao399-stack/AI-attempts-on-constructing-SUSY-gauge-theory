import TargetCenteredSusceptibility.Vacuum
import TargetCenteredSusceptibility.Plateau
import Paper.Bilinear

/-! One support radius for the index and both chiral readings. The reversed orientation has exactly the same operator norm. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def OnSupport (N : ℕ+) (c : SU2 → ℝ) : Prop :=
  ∀ (β : ℝ) (U : GaugeField (N*2)), wilsonWeight β c U ≠ 0 →
    Regular (fermionLinks U) ∧ ∃ k : ℤ,
      latticeIndex (opposite N) (fermionLinks U) = 4*k

theorem faces {ε : ℝ} (small : ∀ g, c g ≠ 0 → ‖g.val-1‖ ≤ ε)
    (β : ℝ) (U : GaugeField N) (hw : wilsonWeight β c U ≠ 0) :
    ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ ε := by
  have p (x) (i j : Fin 4) (h : i < j) : Paper.size (plaquette U x i j) ≤ ε := by
    have t := (Finset.prod_ne_zero_iff.mp hw) (x,i,j) (Finset.mem_univ _)
    rw [if_pos h] at t
    exact small _ (right_ne_zero_of_mul t)
  intro x i j h
  rcases lt_or_gt_of_ne h with a|a
  · exact p x i j a
  · rw [plaquette_flip]
    exact (size_inv _).le.trans (p x j i a)

theorem simultaneous :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ c : SU2 → ℝ,
      (∀ g, c g ≠ 0 → ‖g.val-1‖ ≤ ε) → ∀ M : ℕ+, OnSupport (M*2*B) c := by
  obtain ⟨b,h⟩ := index_multiple
  refine ⟨b,fun B hB => ?_⟩
  obtain ⟨ε,hε,a⟩ := h B hB
  exact ⟨ε,hε,fun _ small M β U hw => a M _ U (faces small β U hw)⟩

theorem first_bilinears (s : OnSupport N c) (β : ℝ) (x : Lattice N) (u : Bool) :
    expectation β c (fun U => latticeField x U (.bilinear u)) = 0 := by
  suffices latticeIntegral β c (fun U => latticeField x U (.bilinear u)) = 0 by
    rw [expectation,this,zero_div]
  apply integral_eq_zero_of_ae
  filter_upwards [] with U
  by_cases w : wilsonWeight β c U = 0
  · simp [w]
  obtain ⟨r,_,e⟩ := s β U w
  have t := bilinear_vanishes (opposite N) (fermionLinks U) r e U x u
  exact (congrArg ((wilsonWeight β c U : ℂ) * ·) t).trans (mul_zero _)

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.OnSupport
#print axioms TargetCenteredSusceptibility.faces
#print axioms TargetCenteredSusceptibility.simultaneous
#print axioms TargetCenteredSusceptibility.first_bilinears
