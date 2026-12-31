import ChargeLimit.ContactNecessary

/-! Two powers suffice and two powers are necessary. They may have
different orders. Both orders are consequences of testing all joint
Schwartz functions if the subtracted values are pointwise bounded. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

open SchwartzKernel

def Moderate (l : Filter ι) (n : ι → ℕ+) (u : ι → ℝ) (B : ι → ℂ) : Prop :=
  (∃ m : ℕ, Tendsto (fun r => ‖B r‖ * u r ^ m) l (𝓝 0)) ∧
  (∃ j : ℕ, Tendsto (fun r => ‖B r‖ * (2 / ((n r:ℝ)*u r))^j) l (𝓝 0))

lemma multiply_once {s : ι → ℝ} (hs : Tendsto s l (𝓝 0)) (hp : ∀ᶠ r in l, 0 < s r)
    {K : ℝ} (hb : ∀ᶠ r in l, ‖B r‖ * s r ^ m ≤ K) :
    Tendsto (fun r => ‖B r‖ * s r ^ (m+1)) l (𝓝 0) := by
  have ht := hs.const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hp] with r hr
    positivity
  filter_upwards [hp,hb] with r hr he
  rw [pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he hr.le

variable {F : ι → Dual}

theorem Exact.necessary (h : Exact l n u F A) (hs : Cubes.Scaling l n u)
    (hb : ∀ f, Bornology.IsBounded (Set.range fun r => subtract F B r f)) :
    Moderate l n u B := by
  obtain ⟨m,C,hC,hm⟩ := common_order (G:=subtract F B) hb
  constructor
  · refine ⟨m+4+1,multiply_once hs.spacing hs.pos (K:=C * sn m Blind.seed / ‖delta Blind.seed‖) ?_⟩
    filter_upwards [h,hs.pos,hs.spacing.eventually (gt_mem_nhds zero_lt_one)] with r he hr hu
    exact Blind.mesh hr hu.le hC (hm r) he
  have ht : Tendsto (fun r => 2 / ((n r:ℝ)*u r)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs.period
  refine ⟨m+1,multiply_once ht ?_ (K:=2^m * (C * (2^m * (2^m * sn m Blind.seed))) /
    ‖delta Blind.seed‖) ?_⟩
  · filter_upwards [hs.pos] with r hr
    positivity
  filter_upwards [h,hs.pos,hs.period.eventually (eventually_ge_atTop 1)] with r he hr hu
  exact Blind.period hr hu hC (hm r) he

end ChargeLimit.Contact
