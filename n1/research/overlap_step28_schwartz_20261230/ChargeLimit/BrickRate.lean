import ChargeLimit.BrickCenter

/-! One decay parameter compatible with both the Schur response and the weighted coercivity margin. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)

structure Rate (L : Bounds c) (p q : ℝ) : Prop where
  pos : 0 < p
  lt : p < 1
  compatible : q ≤ p^4
  small : 1 / p^2 ≤ 1 + tolerance L

theorem rate_exists (L : Bounds c) (hq : q < 1) : ∃ p, Rate L p q := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hs := (tendsto_const_nhds (x:=(1:ℝ))).div (ht.pow 2) (by norm_num)
  have h : ∀ᶠ t : ℝ in 𝓝[<] 1, Rate L t q := by
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds zero_lt_one),
      (ht.pow 4).eventually (lt_mem_nhds (by simpa using hq : q < (1:ℝ)^4)),
      hs.eventually (gt_mem_nhds (show (1:ℝ)/1^2 < 1+tolerance L by
        simpa using tolerance_pos L))] with t ht hp hc hd
    exact ⟨hp,ht,hc.le,hd.le⟩
  exact h.exists

lemma Rate.join (h : Rate L p q) (hq : 0 < q) (x y z : Index N) :
    q ^ steps x z * q ^ steps y z ≤ p ^ steps x y * p ^ steps x z := by
  have hh : q ≤ p^2 :=
    h.compatible.trans (pow_le_pow_of_le_one h.pos.le h.lt.le (by decide))
  exact (mul_le_mul (pow_le_pow_left₀ hq.le hh _) (pow_le_pow_left₀ hq.le hh _)
    (pow_nonneg hq.le _) (pow_nonneg (sq_nonneg _) _)).trans
    (LocalResponse.path_two h.pos.le h.lt rfl x y z)

def factor (p : ℝ) (x y z : Index N) := p ^ steps y z / p ^ steps x z

lemma factor_pos (hp : 0 < p) (x y z : Index N) : 0 < factor p x y z := by
  unfold factor
  positivity

lemma factor_inv (p : ℝ) (x y : Index N) : (factor p x y)⁻¹ = factor p y x := by
  funext z
  simp [factor]

end ChargeLimit.BoxLaw
