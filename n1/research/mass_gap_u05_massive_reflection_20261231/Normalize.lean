import MassBridge.Periods

/-! Normalize separated tuples as in BoundsSplit.to_unit, using the actual ordered readings with their own scalar subtraction. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
open XuGap.CommonOS
variable {f g : Fin k → Test}
variable {ρ ε : ℝ} {X : ArrayOf Label} {G : Set Label} {p c : ℕ → ℕ}

theorem normalize_apart {k : ℕ} {ρ ε : ℝ} (r : ℕ) {f : Fin k → Test} (hf : Apart ρ ε f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Fin k → Test, Apart ρ ε g ∧ (∀ j, ∀ q ≤ r, SchwartzMap.seminorm ℂ 0 q (g j) ≤ 1) ∧
      ∀ (R : Renormalization tr) i N V, ‖readings R i N k V f‖ =
        (∏ j, ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ)) * ‖readings R i N k V g‖ := by
  set t : Fin k → ℝ := fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ with ht
  have h0 : ∀ j, 0 < t j := fun j => by have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) (f j); simp only [t]; linarith
  have hs : ∀ j, tsupport (((t j)⁻¹ : ℂ) • f j) ⊆ tsupport (f j) := fun j =>
    closure_mono fun x hx h => hx (by simp [h])
  refine ⟨fun j => ((t j)⁻¹ : ℂ) • f j, ⟨fun j => (hs j).trans (hf.1 j), fun j j' hj x hx y hy =>
    hf.2 j j' hj x (hs j hx) y (hs j' hy)⟩, fun j q hq => ?_, fun R i N V => ?_⟩
  · rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (h0 j).le, inv_mul_le_one₀ (h0 j)]
    exact (le_norms hq _).trans (by simp only [t]; linarith)
  · have : f = fun j => (t j : ℂ) • (((t j)⁻¹ : ℂ) • f j) := by
      funext j
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast (h0 j).ne'), one_smul]
    conv_lhs => rw [this]
    rw [readings_scale, norm_mul, norm_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_of_nonneg (h0 j).le]

theorem apart_unit {𝓥 : Finset Label} {k r : ℕ} {ρ ε : ℝ} {V : Fin k → Label} (hV : ∀ j, V j ∈ 𝓥) {g : Fin k → Test}
    (hg : Apart ρ ε g) (h1 : ∀ j, ∀ q ≤ r, SchwartzMap.seminorm ℂ 0 q (g j) ≤ 1) :
    UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (BoundsSplit.word V g) where
  len := by simp [BoundsSplit.word]
  label p hp := by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hV j
  supp p hp := by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hg.1 j
  norm p hp := by obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact h1 j
  sep := by
    unfold BoundsSplit.word
    rw [List.pairwise_ofFn]
    exact hg.2

#print axioms MassBridge.normalize_apart
#print axioms MassBridge.apart_unit

end MassBridge
end
