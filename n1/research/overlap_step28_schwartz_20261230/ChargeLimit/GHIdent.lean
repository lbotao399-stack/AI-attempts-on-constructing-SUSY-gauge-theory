import ChargeLimit.GHError

/-! The stencil sums exactly to zero. Each remaining label carries an absolutely summable error. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m R : ℝ} {p : Base}
open FiniteScreen (period_pos real_top mesh_limit eventually_four)
open FiniteDet (corner)
open Screening (quad Sites)
open RealWave (energy uniform waves)

lemma sum_even (N : ℕ+) (i : Fin 4) (hm : m ≠ 0) (d : ℤ) :
    (∑ k : Lattice N, Screening.even (profile i (mesh N) m (node k)) (d:ℝ)) = 0 := by
  simp only [Screening.even,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
  rw [integer_zero N i hm d,← Int.cast_neg,integer_zero N i hm,
    ← Int.cast_zero (R:=ℝ),integer_zero N i hm]
  norm_num

theorem subtracted (N : ℕ+) (i : Fin 4) (hm : m ≠ 0) :
    mesh N^2 * uniform N i (mesh N*m) =
      ∑ k : Lattice N, correction i m (mesh N) (node k) := by
  have h₁ := sum_even N i hm 1
  have h₂ := sum_even N i hm 2
  norm_num only [Int.cast_one,Int.cast_ofNat] at h₁ h₂
  rw [mesh_quad N i hm]
  simp only [correction,stencil,mul_one,Finset.sum_sub_distrib,← Finset.sum_div,
    ← Finset.mul_sum,h₁,h₂,mul_zero,sub_zero,zero_div]

theorem tail (hm : 0 < m) (i : Fin 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ+, ∀ x ∈ boxes N, max 32 m ≤ ‖x‖ →
      |correction i m (mesh N) (MeshLimit.sample x)| ≤ C * major x := by
  obtain ⟨C,hc,hb⟩ := bound i
  refine ⟨C/6,by positivity,?_⟩
  intro N x hx hr
  have ht : 32 ≤ ‖x‖ := (le_max_left _ _).trans hr
  have ht' : 0 < ‖x‖ := by linarith
  have hs := MeshLimit.active hm ((le_max_right _ _).trans hr) (by linarith : 4 ≤ ‖x‖)
    (Or.inl hx) (MeshLimit.sample_zone hx) (MeshLimit.near x)
  have hp : 2*‖x‖⁻¹ ≤ 1/16 := by rw [← div_eq_mul_inv,div_le_iff₀ ht']; linarith
  rw [normalized ht' hm,major_outside (by linarith : 1 ≤ ‖x‖)]
  have hv := (profile_global i (div_pos hm ht').ne' (mesh N*‖x‖) (‖x‖⁻¹ • MeshLimit.sample x)).of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(5:ENat))))
  exact (stencil_bound (inv_pos.mpr ht') hv (fun y hy => hb _ hs y (hy.trans hp))).trans_eq
    (by ring)

end ChargeLimit.VectorLoop.Holonomy
