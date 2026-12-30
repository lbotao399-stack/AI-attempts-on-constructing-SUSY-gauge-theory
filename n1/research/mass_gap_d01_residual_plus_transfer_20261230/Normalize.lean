import MassLift.Centered
import MassLift.Supports

/-! One common complex scaling for spatially separated words. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
/-- Nothing here singles out the time axis. -/
def Apart {k : ℕ} (f : Fin k → Test) : Prop :=
  (∀ j, HasCompactSupport (f j)) ∧
  ∀ i j, i < j → Disjoint (tsupport (f i)) (tsupport (f j))

theorem margin {k : ℕ} {f : Fin k → Test} (h : Apart f) :
    ∃ ρ ε : ℝ, 0 < ε ∧ (∀ i, tsupport (f i) ⊆ Metric.closedBall 0 ρ) ∧
      ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), ε ≤ ‖x - y‖ :=
  reserves (fun i => tsupport (f i)) h.1 h.2

/-- We keep a complex equality for the correlations, since normalizing
the two absolute values separately would lose the comparison. -/
theorem normalize {𝓥 : Finset Label} {k : ℕ} {ρ ε : ℝ} {V : Fin k → Label}
    (hV : ∀ i, V i ∈ 𝓥) (f : Fin k → Test)
    (hb : ∀ i, tsupport (f i) ⊆ Metric.closedBall 0 ρ)
    (hd : ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), ε ≤ ‖x - y‖)
    (r : ℕ) :
    ∃ (g : Fin k → Test) (c : Fin k → ℂ), f = (fun i => c i • g i) ∧
      UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (BoundsSplit.word V g) := by
  let t : Fin k → ℝ := fun i =>
    (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f i) + 1
  have ht : ∀ i, 0 < t i := fun i => by
    have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) (f i)
    dsimp only [t]
    linarith
  let g := fun i => ((t i : ℂ)⁻¹) • f i
  have hs : ∀ i, tsupport (g i) ⊆ tsupport (f i) := fun i =>
    closure_mono fun x hx h => hx (by simp [g, h])
  refine ⟨g, fun i => t i, ?_, ?_⟩
  · funext i
    dsimp only [g]
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (ht i).ne'), one_smul]
  · constructor
    · simp [BoundsSplit.word]
    · intro p hp
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      exact hV i
    · intro p hp
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      exact (hs i).trans (hb i)
    · intro p hp j hj
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      change SchwartzMap.seminorm ℂ 0 j (((t i : ℂ)⁻¹) • f i) ≤ 1
      rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht i).le,
        inv_mul_le_one₀ (ht i)]
      exact (le_norms hj _).trans (by dsimp only [t]; linarith)
    · unfold BoundsSplit.word
      rw [List.pairwise_ofFn]
      exact fun i j hij x hx y hy => hd i j hij x (hs i hx) y (hs j hy)

#print axioms MassLift.Apart
#print axioms MassLift.margin
#print axioms MassLift.normalize

end MassLift
end
