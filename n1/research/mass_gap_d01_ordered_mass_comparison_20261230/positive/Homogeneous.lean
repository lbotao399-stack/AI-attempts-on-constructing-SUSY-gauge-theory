import PositiveMass.Limits
import PositiveMass.Leaves

/-! A bound for arbitrary tests after scaling. Zero seminorms and empty tuples are included. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr} {F H : ℕ → ℕ → Word → ℂ}
variable {tr' : Trajectory} {S : Renormalization tr'} {W : Schwinger} {v : Vacua}

theorem unit_error (h : Uniform (Xi.corrA R) (Xi.corrA S)) {k : ℕ} (V : Fin k → Label) :
    ∃ r : ℕ, ∀ᶠ N in atTop, ∀ i ≤ N, ∀ f : Fin k → Test,
      (∀ j, ∀ a ≤ r, SchwartzMap.seminorm ℂ 0 a (f j) ≤ 1) →
      ‖R.corr i N V f - S.corr i N V f‖ ≤ tolerance N := by
  classical
  obtain ⟨r,hr⟩ := h
  let A := Finset.univ.image V
  refine ⟨r A,?_⟩
  filter_upwards [hr A k 1] with N hn i hi f hf
  rw [← LatticeDag.Xi.corrA_ofFn,← LatticeDag.Xi.corrA_ofFn]
  refine hn i hi _ (by simp) ?_ ?_
  · intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  · intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    exact hf j

theorem rescale (V : Fin k → Label) (f : Fin k → Test) (c : Fin k → ℝ)
    (hc : ∀ j, 0 < c j) :
    ‖R.corr i N V f - S.corr i N V f‖ =
      (∏ j, c j) * ‖R.corr i N V (fun j => ((c j)⁻¹ : ℂ) • f j) -
        S.corr i N V (fun j => ((c j)⁻¹ : ℂ) • f j)‖ := by
  have e : f = (fun j => (c j : ℂ) • (((c j)⁻¹ : ℂ) • f j)) := by
    funext j
    rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast (hc j).ne'),one_smul]
  conv_lhs => rw [e]
  rw [corr_scale R,corr_scale S,← mul_sub,norm_mul,norm_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [Complex.norm_real, Real.norm_of_nonneg (hc j).le]

theorem Uniform.seminorm (h : Uniform (Xi.corrA R) (Xi.corrA S)) (V : Fin k → Label) :
    ∃ r : ℕ, ∀ᶠ N in atTop, ∀ i ≤ N, ∀ f : Fin k → Test,
      ‖R.corr i N V f - S.corr i N V f‖ ≤ tolerance N * semi (norms r) f := by
  obtain ⟨r,hr⟩ := unit_error h V
  refine ⟨r,?_⟩
  filter_upwards [hr] with N hn i hi f
  refine le_of_forall_pos_le_add fun η hη => ?_
  let a := fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)
  obtain ⟨δ,hδ,hp⟩ := prod_eps a (tolerance N) hη
  have hc : ∀ j, 0 < a j + δ := fun _ => add_pos_of_nonneg_of_pos (apply_nonneg _ _) hδ
  rw [rescale V f _ hc]
  refine le_trans ?_ hp
  rw [mul_comm (tolerance N)]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun j _ => (hc j).le)
  apply hn i hi
  intro j l hl
  rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hc j).le,
    inv_mul_le_one₀ (hc j)]
  exact (le_norms hl (f j)).trans (le_add_of_nonneg_right hδ.le)

#print axioms PositiveMass.unit_error
#print axioms PositiveMass.rescale
#print axioms PositiveMass.Uniform.seminorm

end PositiveMass
end
