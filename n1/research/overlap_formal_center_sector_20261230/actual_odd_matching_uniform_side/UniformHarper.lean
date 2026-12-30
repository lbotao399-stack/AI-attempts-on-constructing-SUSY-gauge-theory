import HarperClock
import SpectralCut

/-! Uniform scalar plane bounds for the clock size m = N².
The theorem works for every m ≥ 400, also outside the square case. -/
set_option autoImplicit false
noncomputable section
open YM.CF Matrix Real
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux.Harper

theorem hermitian_operator (n : ℕ) (h : ℝ) : IsSelfAdjoint (operator n h) := by
  simp only [isSelfAdjoint_iff,operator,planeL,star_add,star_sub,star_smul,star_trivial,
    star_one,star_star]
  rw [add_comm (star (clockD _ _)),add_comm (star (cycleS _))]

theorem period_bounds (n : ℕ) (h : ℝ) (hn : 400 ≤ n+1) (per : (n+1:ℝ)*h = 2*π) :
    0 < h ∧ h ≤ 16/1000 := by
  have p : (400:ℝ) ≤ n+1 := by exact_mod_cast hn
  have pos : 0 < h := pos_of_mul_pos_right (per.trans_gt (by positivity)) (by linarith)
  exact ⟨pos,by linarith only [per,mul_le_mul_of_nonneg_right p pos.le,form_pi]⟩

theorem uniform_harper (n : ℕ) (h : ℝ) (hn : 400 ≤ n+1) (per : (n+1:ℝ)*h = 2*π) :
    ∃ (g : Fin (n+1) → ℂ) (μ : ℝ), star g ⬝ᵥ g = 1 ∧
      operator n h *ᵥ g = (μ:ℂ) • g ∧ 49/100*h ≤ μ ∧
      μ • (1:Op (Fin (n+1))) ≤ operator n h ∧
      (146/100*h) • (1:Op (Fin (n+1))) -
        (97/100*h) • vecMulVec g (star g) ≤ operator n h := by
  obtain ⟨pos,small⟩ := period_bounds n h hn per
  have result := spectral_cut (operator n h) (hermitian_operator n h) _ _ 0
    (full pos small per) (puncture pos small per)
  rwa [show (146:ℝ)/100*h-49/100*h=97/100*h by ring] at result

theorem matching_plane (N n : ℕ) (side : 20 ≤ N) (dim : n+1 = N^2) :
    let h := 2*π/(N:ℝ)^2
    let L := planeL (clockD n (cartanPhase (π/(N:ℝ)^2) (0,0))) (cycleS n)
    ∃ (g : Fin (n+1) → ℂ) (μ : ℝ), star g ⬝ᵥ g = 1 ∧
      L *ᵥ g = (μ:ℂ) • g ∧ 49/100*h ≤ μ ∧ μ • (1:Op (Fin (n+1))) ≤ L ∧
      (146/100*h) • (1:Op (Fin (n+1))) - (97/100*h) • vecMulVec g (star g) ≤ L := by
  have hn : 400 ≤ n+1 := by rw [dim]; nlinarith
  have den : (n:ℝ)+1 = (N:ℝ)^2 := by exact_mod_cast dim
  have hN : (0:ℝ) < N := by exact_mod_cast show 0 < N by omega
  have per : ((n:ℝ)+1) * (2*π/(N:ℝ)^2) = 2*π := by rw [den]; field_simp
  have e := uniform_harper n _ hn per
  simp only [operator,phase,show 2*π/(N:ℝ)^2/2 = π/(N:ℝ)^2 by ring] at e
  exact e

#print axioms hermitian_operator
#print axioms period_bounds
#print axioms uniform_harper
#print axioms matching_plane
end Actual1655.EvenFlux.Harper
