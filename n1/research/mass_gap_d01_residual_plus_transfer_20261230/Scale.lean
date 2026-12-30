import MassLift.Admissible
import LatticeDag.Bounds

/-! Exact homogeneous normalization, including zero entries. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

theorem size_zero (r : ℕ) {f : Test} (hf : size (norms r) f = 0) : f = 0 := by
  ext x
  have h := (SchwartzMap.norm_le_seminorm ℂ f x).trans (le_norms (Nat.zero_le r) f)
  exact norm_le_zero_iff.mp (h.trans hf.le)

theorem exact_scale {𝓥 : Finset Label} {ρ ε : ℝ} {V : Fin k → Label}
    (hV : ∀ i, V i ∈ 𝓥) (f : Fin k → Test)
    (hb : ∀ i, tsupport (f i) ⊆ Metric.closedBall 0 ρ)
    (hd : ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), ε ≤ ‖x - y‖)
    (r : ℕ) :
    ∃ g : Fin k → Test, f = (fun i => (size (norms r) (f i) : ℂ) • g i) ∧
      UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (BoundsSplit.word V g) := by
  let t : Fin k → ℝ := fun i => size (norms r) (f i)
  have ht : ∀ i, 0 ≤ t i := fun i => apply_nonneg _ _
  let g := fun i => ((t i : ℂ)⁻¹) • f i
  have hs : ∀ i, tsupport (g i) ⊆ tsupport (f i) := fun i =>
    closure_mono fun x hx h => hx (by simp [g, h])
  refine ⟨g, ?_, ?_⟩
  · funext i
    change f i = (t i : ℂ) • (((t i : ℂ)⁻¹) • f i)
    rcases (ht i).eq_or_lt with h|h
    · rw [← h, Complex.ofReal_zero, zero_smul]
      exact size_zero r h.symm
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h.ne'), one_smul]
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
      rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht i)]
      rcases (ht i).eq_or_lt with h|h
      · simp [← h]
      · rw [inv_mul_le_one₀ h]
        exact le_norms hj _
    · unfold BoundsSplit.word
      rw [List.pairwise_ofFn]
      exact fun i j hij x hx y hy => hd i j hij x (hs i hx) y (hs j hy)

theorem scale_reading {tr : Trajectory} (R : Renormalization tr)
    (i N : ℕ) (V : Fin k → Label) (r : ℕ) (f g : Tests k)
    (e : f = fun j => (size (norms r) (f j) : ℂ) • g j) :
    ‖R.corr i N V f‖ = ‖R.corr i N V g‖ * ∏ j, size (norms r) (f j) := by
  conv_lhs => rw [e]
  rw [corr_scale, norm_mul, norm_prod, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real,
    Real.norm_of_nonneg (apply_nonneg _ _)]

#print axioms MassLift.size_zero
#print axioms MassLift.exact_scale
#print axioms MassLift.scale_reading

end MassLift
end
