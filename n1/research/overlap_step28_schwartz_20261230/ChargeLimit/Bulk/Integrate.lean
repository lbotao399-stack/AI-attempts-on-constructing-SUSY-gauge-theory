import ChargeLimit.Bulk.Cosine

/-! Transfer the finite sampling estimate to the physical product Haar integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
variable {E : Type} [Fintype E] {N : ℕ+} {t a d b r s J K H : ℝ}
  {f : Links E → ℝ} {u : Space E} {g : Space E → ℝ} {x : Links E} {W : LocalHaar.Window}

theorem local_average (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f x ≠ 0 → dist x 1 ≤ W.d)
    {n : ℕ} (hr : 0 ≤ r) (ha : r ≤ W.a) (hH : 0 ≤ H)
    (h : ∀ u : Space E, ‖u‖ ≤ r →
      H ≤ ∑ j ∈ Finset.range n, f (put (sample n j • u))) :
    H * (chartFactor W * r^3)^Fintype.card E ≤ n * ∫ x, f x ∂law E := by
  obtain ⟨J,hj⟩ := formula W E
  have hh := jacobian hj hc hp hs
  have hv := scaled_mass hj hr
  have hg : Continuous (fun u => f (put u)) := hc.comp (LocalHaar.put_cont E)
  have hk := angular_sum hg (fun _ => hp _) hr ha h
  let d := Fintype.card E
  let P := Gibbs.mass (W.d/2) * r^3
  let c := Real.cos 1
  let v := volume.real (closedBall (0:Space E) r)
  let I := ∫ u in closedBall (0:Space E) W.a, f (put u)
  have hcp : 0 ≤ c^d := pow_nonneg cos_pos.le _
  have hJ := hj.1
  have he : (chartFactor W * r^3)^d * 8^d = P^d * c^d := by
    rw [← mul_pow,← mul_pow]
    congr 1
    unfold P chartFactor c
    ring
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (8:ℝ)^d)
  calc
    _ = H * (P^d * c^d) := by rw [mul_assoc,he]
    _ ≤ H * (J * v * c^d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv hcp) hH
    _ = (H*v) * (J*c^d) := by ring
    _ ≤ (n*(8^d * I)) * (J*c^d) :=
      mul_le_mul_of_nonneg_right hk (mul_nonneg hJ.le hcp)
    _ = n * (J * (c^d * I)) * 8^d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)

end ChargeLimit.Bulk
