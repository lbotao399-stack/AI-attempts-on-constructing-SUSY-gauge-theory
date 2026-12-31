import ChargeLimit.WardAxis
import ChargeLimit.WardJoint

/-! Periodic divided differences have precisely the derivative
of the ordered limit, at the original lattice spacing. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {R : ℝ}

theorem inside (n : ℕ) (ha : 0 < L.a n)
    (hr : 2*(R+L.a n) < (L.N n:ℝ)*L.a n)
    (hf : ∀ z ∈ tsupport g, ‖z‖ ≤ R) (j : Fin (k+1)) (m : Fin (k+1) → Paper.Field) (μ : Fin 4) :
    edgeTable (L.N n) (L.a n) (L.β n) L.c (L.Z n) j m g μ =
      step L m g (axis j μ) n (L.a n) := by
  have hp : 4*(k+1) = 4*k+3+1 := by omega
  have ha' : (L.a n:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [edgeTable,jump,Finset.mul_sum,step,path]
  unfold Regulators.correlation latticeCorrelation
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : edge (L.a n) g j μ y = shift g (-axis j μ) (L.a n) (sample (L.a n) y)
      - g (sample (L.a n) y) := by
    exact congrArg (· - _) (from_inside ha hr hf y j μ)
  rw [he,hp,pow_succ]
  unfold sample Finite.letters Finite.mixed
  field_simp
  ring

theorem edge_limit {D : Data} (hl : L.Scaling) (ht : ConvergesAt L D (k+1))
    (hg : TimeOrdered g) (j : Fin (k+1)) (m : Fin (k+1) → Paper.Field)
    (μ : Fin 4) :
    Tendsto (fun n => edgeTable (L.N n) (L.a n) (L.β n) L.c (L.Z n) j m g μ)
      atTop (𝓝 (D.get m (diff (axis j μ) g))) := by
  obtain ⟨R,hR⟩ := hg.1.isCompact.isBounded.exists_norm_le
  refine (moving ht m hg _ hl.positive hl.spacing).congr' ?_
  filter_upwards [hl.spacing.eventually (gt_mem_nhds zero_lt_one),
    hl.period.eventually (eventually_gt_atTop (2*(R+1)))] with n hn hp
  apply (inside n (hl.positive n) _ hR j m μ).symm
  have he : L.a n < 1 := hn
  exact lt_trans (by linarith : 2*(R+L.a n) < 2*(R+1)) hp

end ChargeLimit.LatticeWard
