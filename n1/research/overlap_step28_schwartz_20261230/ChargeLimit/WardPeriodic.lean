import ChargeLimit.WardSlide

/-! The periodic lattice derivative agrees eventually with the Euclidean
translated secant for arbitrary weights. The period can vary. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {j : Fin (k+1)}
variable {p : Marks L (k+1)} {D : 𝓢(Points (k+1),ℂ) → ℂ}

lemma stepped_eq (L : Regulators) (p : Marks L (k+1)) (n : ℕ) (ha : 0 < L.a n)
    {R : ℝ} (hr : 2*(R+L.a n) < (L.N n:ℝ)*L.a n)
    (hf : ∀ z ∈ tsupport g, ‖z‖ ≤ R) (j : Fin (k+1)) (μ : Fin 4) :
    stepped (L.a n) (p n) j μ g =
      (slide L p g (axis j μ) n (L.a n) - sampled L p n g) / (L.a n:ℂ) := by
  have hp : 4*(k+1) = 4*k+3+1 := by omega
  have ha' : (L.a n:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [stepped,Finset.mul_sum,slide,sampled,weigh_eq,weigh_eq,← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : edge (L.a n) g j μ y = shift g (-axis j μ) (L.a n) (sample (L.a n) y)
      - g (sample (L.a n) y) := congrArg (· - _) (from_inside ha hr hf y j μ)
  rw [he,hp,pow_succ]
  field_simp
  ring

theorem Reads.stepped_limit (h : Reads L p D) (hl : L.Scaling)
    (hg : TimeOrdered g) (j : Fin (k+1)) (μ : Fin 4) :
    Tendsto (fun n => stepped (L.a n) (p n) j μ g) atTop
      (𝓝 (D (diff (axis j μ) g))) := by
  obtain ⟨R,hR⟩ := hg.1.isCompact.isBounded.exists_norm_le
  refine (h.moving hg _ hl.positive hl.spacing).congr' ?_
  filter_upwards [hl.spacing.eventually (gt_mem_nhds zero_lt_one),
    hl.period.eventually (eventually_gt_atTop (2*(R+1)))] with n hn hp
  apply (stepped_eq L p n (hl.positive n) _ hR j μ).symm
  have he : L.a n < 1 := hn
  exact lt_trans (by linarith : 2*(R+L.a n) < 2*(R+1)) hp

end ChargeLimit.LatticeWard
