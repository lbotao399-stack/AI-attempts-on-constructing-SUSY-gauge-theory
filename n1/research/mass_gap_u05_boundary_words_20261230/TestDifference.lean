import BoundaryWords.HalfStep

/-! All iterated differences remain Schwartz tests. Each difference gains one power of spacing uniformly over the entire ambient Euclidean space. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}

def diffTest (v : E4) (φ : Test) : ℕ → Test
  | 0 => φ
  | k+1 => shiftT v (diffTest v φ k) - diffTest v φ k

theorem profile_minus (γ : List (Fin 4)) (φ ψ : Test) :
    profile γ (φ-ψ) = profile γ φ - profile γ ψ := by
  induction γ with
  | nil => rfl
  | cons μ γ ih =>
    simp only [profile,List.foldr_cons] at ih ⊢
    rw [ih,map_sub]

theorem step_profile (v : E4) (φ : Test) (k : ℕ) (γ : List (Fin 4)) (x : E4) :
    profile γ (diffTest v φ (k+1)) x =
    profile γ (diffTest v φ k) (x-v) - profile γ (diffTest v φ k) x := by
  rw [diffTest,profile_minus,SchwartzMap.sub_apply,
    profile_shift (v:=v) (f:=diffTest v φ k) (fun x => rfl)]

theorem difference_small (μ : Fin 4) (φ : Test) (k : ℕ) (γ : List (Fin 4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 ≤ a → ∀ x,
      ‖profile γ (diffTest (normal μ (-a/2)) φ k) x‖ ≤ C * a^k := by
  induction k generalizing γ with
  | zero =>
    refine ⟨SchwartzMap.seminorm ℂ 0 0 (profile γ φ),apply_nonneg _ _,fun a _ x => ?_⟩
    simpa only [diffTest,pow_zero,mul_one] using SchwartzMap.norm_le_seminorm ℂ (profile γ φ) x
  | succ k ih =>
    obtain ⟨C,nn,b⟩ := ih ((μ-1)::γ)
    refine ⟨C/2,by positivity,fun a ha x => ?_⟩
    rw [step_profile]
    apply (step_bound μ x ha (b a ha)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

#print axioms BoundaryWords.diffTest
#print axioms BoundaryWords.profile_minus
#print axioms BoundaryWords.step_profile
#print axioms BoundaryWords.difference_small

end BoundaryWords
end
