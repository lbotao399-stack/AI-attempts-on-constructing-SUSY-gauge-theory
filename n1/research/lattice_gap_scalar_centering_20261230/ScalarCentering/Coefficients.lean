import ScalarCentering.Counterprofile
import ScalarCentering.Marks

namespace ScalarCentering

variable {X : Box} {t N m : ℕ}

/-- Read a scalar density by testing the finite functional on the coordinate
vectors. This construction is not used for upper bounds. -/
noncomputable def coefficients (b : ℝ) (T : (Grid m → ℝ) →ₗ[ℝ] ℝ) : Density m ℝ ℝ :=
  fun r => (b ^ 4)⁻¹ • T.comp (LinearMap.single ℝ (fun _ => ℝ) r)

theorem read_coefficients {b : ℝ} (hb : 0 < b) (T : (Grid m → ℝ) →ₗ[ℝ] ℝ)
    (g : Point → ℝ) :
    root b (coefficients b T) g = T (fun r => g (site b r)) := by
  simp only [root, coefficients, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.single_apply, ← Finset.smul_sum, ← map_sum]
  rw [smul_inv_smul₀ (by positivity : b ^ 4 ≠ 0),
    Finset.univ_sum_single (fun r => g (site b r))]

theorem child_factor (X : Box) (ht : t < N) :
    X.m t N = X.L * X.m (t+1) N := by
  unfold Box.m
  rw [show N - t = N - (t+1) + 1 by omega, pow_succ, mul_comm]

def embed (X : Box) (ht : t < N) (r : Grid X.L) : Grid (X.m t N) :=
  fun i => ⟨(r i).val * X.m (t+1) N, by
    rw [child_factor X ht]
    exact Nat.mul_lt_mul_of_pos_right (r i).isLt (NeZero.pos _)⟩

theorem embed_site (X : Box) (ht : t < N) (r : Grid X.L) :
    site (X.a N) (embed X ht r) = site (X.a (t+1)) r := by
  ext i
  simp only [site, embed, Nat.cast_mul, mesh_ratio X (show t+1 ≤ N from ht), mul_assoc]

/-- A linear functional on the same finest residues, including the last
generation t=N-1. -/
noncomputable def stencil (X : Box) (ht : t < N) (ε : ℝ) :
    (Grid (X.m t N) → ℝ) →ₗ[ℝ] ℝ :=
  (price X.L 1 ε t * ((X.a t)⁻¹ * resolution X.L t)) •
    (LinearMap.proj 0 -
      ((X.L : ℝ) ^ 4)⁻¹ • ∑ r : Grid X.L, LinearMap.proj (embed X ht r))

theorem stencil_read (X : Box) (ht : t < N) (ε : ℝ) (g : Point → ℝ) :
    root (X.a N) (coefficients (X.a N) (stencil X ht ε)) g =
      price X.L 1 ε t * probe X t g := by
  have he : site (X.a N) (0 : Grid (X.m t N)) = 0 := by ext; simp [site]
  rw [read_coefficients (spacing X N).1]
  simp only [stencil, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.proj_apply,
    LinearMap.sum_apply, he, embed_site, smul_eq_mul, probe, childDifference, mean, mul_assoc]

end ScalarCentering

#print axioms ScalarCentering.read_coefficients
#print axioms ScalarCentering.child_factor
#print axioms ScalarCentering.embed_site
#print axioms ScalarCentering.stencil_read
