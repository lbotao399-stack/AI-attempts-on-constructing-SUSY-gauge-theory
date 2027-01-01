import RatioWords.Charge

/-! Common displacement estimates before summation over the torus or over labels. The exponential pointwise bound also applies to every admissible marked majorant. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
open WindowJets (Control Locality Family cost mass discrepancy)
open ActualSelectedWindowMean851 (actualFullMean)
variable [Fintype G]
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : X}
  {N : ℕ} {D ρ μ M B T r S : ℝ} {U : X → Matrix G G ℝ} {j : G → ℝ}

theorem point (b : Bounds d σ A P) (i j : G) :
    A i j ≤ decay d σ P i j := by
  have h : A i j * Real.exp (σ*d i j) ≤ P :=
    (Finset.single_le_sum (f := fun k => A i k * Real.exp (σ*d i k))
      (fun k _ => mul_nonneg (b.nn _ _) (Real.exp_nonneg _)) (Finset.mem_univ j)).trans (b.row i)
  rw [decay,neg_mul,Real.exp_neg,← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

theorem root (b : Bounds d σ A P) (i j : G) :
    Real.sqrt (A i j) ≤ decay d (σ/2) (Real.sqrt P) i j := by
  have h := Real.sqrt_le_sqrt (point b i j)
  rw [decay,Real.sqrt_mul b.cost,← Real.exp_half,show -σ*d i j/2 = -(σ/2)*d i j by ring] at h
  exact h

theorem control (b : Control N u t D d σ P U) :
    0 ≤ P ∧ ∀ i j, Real.sqrt |U u i j| ≤ decay d (σ/2) (Real.sqrt P) i j := by
  obtain ⟨R,p,h⟩ := b
  refine ⟨p.cost,fun i j => (Real.sqrt_le_sqrt ?_).trans (root p i j)⟩
  simpa only [Real.norm_eq_abs] using cost (f := fun w => U w i j) (h i j).plain

theorem shells (geo : Geometry d) (hS : 0 ≤ S)
    (shell : ∀ i, (∑ j, Real.exp (-(σ/2)*d i j)) ≤ S) (P : ℝ) :
    Bounds d 0 (decay d (σ/2) (Real.sqrt P)) (Real.sqrt P * S) :=
  WindowJets.decay_bounds geo (Real.sqrt_nonneg _) hS (by simpa using shell)

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.point
#print axioms XuGap.RatioWords.root
#print axioms XuGap.RatioWords.control
#print axioms XuGap.RatioWords.shells
