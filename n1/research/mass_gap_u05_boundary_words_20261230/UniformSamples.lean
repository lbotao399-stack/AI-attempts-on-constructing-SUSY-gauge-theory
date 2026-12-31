import BoundaryWords.TestDifference

/-! A finite sample envelope for every translate of an iterated half-step difference. The power in the prefactor is independent of the difference order. -/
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

theorem small_all (tr : Trajectory) (μ : Fin 4) (φ : Test) (k : ℕ) (γ : List (Fin 4)) :
    ∀ᶠ N in atTop, ∀ v x : E4,
      ‖profile γ (shiftT v (diffTest (PairedWords.delta tr μ N) φ k)) x‖ ≤
        scale tr N * (tr.a N)^k := by
  obtain ⟨C,_,g⟩ := difference_small μ φ k γ
  filter_upwards [scale_ge tr C] with N h v x
  rw [profile_shift (v:=v) (f:=diffTest _ _ _) (fun _ => rfl)]
  exact (g _ (tr.a_pos N).le _).trans
    (mul_le_mul_of_nonneg_right h (pow_nonneg (tr.a_pos N).le _))

theorem sample_differences (tr : Trajectory) (i : ℕ) (μ : Fin 4) (φ : Test) (k : ℕ)
    (T : Finset (List (Fin 4))) :
    ∀ᶠ N in atTop, ∀ v, Sample tr i N T (shiftT v (diffTest (PairedWords.delta tr μ N) φ k))
      (scale tr N * (tr.a N)^k) := by
  have e := eventually_all.mpr fun γ : T => small_all tr μ φ k γ.val
  exact e.mono fun _ p v γ h _ => p ⟨γ,h⟩ v _

#print axioms BoundaryWords.small_all
#print axioms BoundaryWords.sample_differences

end BoundaryWords
end
