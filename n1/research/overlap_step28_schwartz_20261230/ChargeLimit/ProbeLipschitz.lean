import ChargeLimit.ProbeBalance

/-! A smooth mark with zero cold value is bounded in square by the full action on the entire compact slice. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

lemma distance_sq (F : Space N) : dist (base F) (base 1)^2 ≤ 128 * action 1 F := by
  have hle : dist (base F) (base 1) ≤ Real.sqrt (128 * action 1 F) := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro e
    apply Real.le_sqrt_of_sq_le
    rw [Pi.sub_apply,base,base,Laplace.unit]
    change Force.chord (fill 1 F e)^2 ≤ _
    apply (Forest.link_le _ _).trans
    have h := Forest.exact_fiber (TreeHaar.fixed 1 F) (TreeHaar.product 1 F)
    rw [Tree.wilson] at h
    unfold action
    linarith
  have hp := Laplace.nonneg (1:GaugeField N) F
  exact (pow_le_pow_left₀ dist_nonneg hle 2).trans_eq (Real.sq_sqrt (by positivity))

lemma balance_zero {g : Fields N → ℝ} (h : Insertion.Balanced (fun F => g (base F))) :
    g (base 1) = 0 := by
  have he (r : SU2) : twist r (1 : Space N) = 1 := by
    funext e
    simp [twist,TreeHaar.act,TreeHaar.cell]
  have hx := h 1
  simp only [he] at hx
  linarith

theorem probe_bound {g : Fields N → ℝ} (hg : ContDiff ℝ 2 g)
    (hz : Insertion.Balanced (fun F => g (base F))) :
    ∃ C > (0:ℝ), ∀ F, g (base F)^2 ≤ C * action 1 F := by
  obtain ⟨r,hr⟩ := (isCompact_univ.image (base_cont N)).isBounded.subset_closedBall 0
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0:Fields N) r) (isCompact_closedBall 0 r)
  have h (F : Space N) := hr (mem_image_of_mem (base (N:=N)) (mem_univ F))
  refine ⟨(K:ℝ)^2 * 128 + 1, by positivity, fun F => ?_⟩
  have hd := hK.dist_le_mul _ (h F) _ (h 1)
  rw [Real.dist_eq,balance_zero hz,sub_zero] at hd
  have hl := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left (distance_sq F) (sq_nonneg (K:ℝ)),
    Laplace.nonneg (1:GaugeField N) F]

end Model

end ChargeLimit.Thermal
