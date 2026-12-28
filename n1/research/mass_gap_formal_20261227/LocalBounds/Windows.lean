import LocalBounds.Fourier
import LocalBounds.Space

/-!
# The two momentum limits of the local lift

A single resolution works for both the bare and smeared quantities in
the physical window. The unbounded output column uses a diagonal limit
over finite left cutoffs. The right momenta alone have rescaled energy
at most one. The unbounded output is never truncated at that scale.
-/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace FourierTransform
namespace XuGap
open Compose

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

local notation "Op" H:max => H →L[ℂ] H
local notation "Test" => SchwartzMap Momentum ℂ
local notation "lo" => 𝓝[>] (0:ℝ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {tr : ℝ → Translations H} {D P : ℝ → Op H} {S : ℝ → Test →ₗ[ℂ] Op H}

variable (mesh : ∀ E, 0 < E → ∃ u : ℕ → D2.Mesh H E,
  (∀ n i, (u n).p i ∈ cap E) ∧ (∀ n x, ‖(u n).atX x‖ ≤ 1) ∧
    ∀ x, Tendsto (fun n => (u n).atX x) atTop (𝓝 ((tr E).L x)))

include mesh in
theorem Compose.window
    (band : ∀ᶠ E in lo, ∀ (f : Test) (x : H),
      convolution (tr E).L (tr E).L (D E) E⁻¹ f x =
        (↑(E^5) : ℂ) • P E (S E f x)) : PhysicalWindow P D S := by
  filter_upwards [self_mem_nhdsWithin,band] with E (he : 0 < E) h
  intro f x
  obtain ⟨u,hu,bu,lu⟩ := mesh E he
  obtain ⟨N,a,p,q,hk,hD,hS⟩ := transfer_lists u u hu hu bu bu lu lu (D E) E⁻¹ f x
  rw [(tr E).l0,one_mul,mul_one] at hD
  rw [h f x] at hS
  exact ⟨N,a,p,q,fun n j hj =>
    ⟨cap_bound (hk n j hj).1,cap_bound (hk n j hj).2⟩,hD,hS⟩

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem diagonal {f : ℕ → ℕ → H} {g : ℕ → H} {x : H}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (g i))) (hg : Tendsto g atTop (𝓝 x)) :
    ∃ n : ℕ → ℕ, Tendsto (fun i => f i (n i)) atTop (𝓝 x) := by
  choose n hn using fun i => ((Metric.tendsto_nhds.mp (hf i)) (1/((i:ℝ)+1))
    (by positivity)).exists
  refine ⟨n,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hg (ε/2) (by positivity),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))]
    with i hi hij
  exact (dist_triangle _ (g i) _).trans_lt (by linarith [hn i])

include mesh in
theorem Compose.whole_column
    (full : ∀ᶠ E in lo, ∀ (f : Test) (x : H), ∃ (b : ℕ → ℝ) (A : ℕ → Op H),
      (∀ n, 0 < b n) ∧ Tendsto
        (fun n => convolution (tr (b n)).L (tr E).L (A n) E⁻¹ f x) atTop (𝓝 (S E f x))) :
    MomentumColumn axis S := by
  filter_upwards [self_mem_nhdsWithin,full] with E (he : 0 < E) h
  intro f x
  obtain ⟨b,A,hb,lim⟩ := h f x
  obtain ⟨v,hv,bv,lv⟩ := mesh E he
  choose u hu bu lu using fun n => mesh _ (hb n)
  choose N a p q hk _ hs using fun n =>
    transfer_lists (u n) v (hu n) hv (bu n) bv (lu n) lv (A n) E⁻¹ f x
  obtain ⟨k,hk'⟩ := diagonal hs lim
  refine ⟨fun n => N n (k n),fun n => a n (k n),
    fun n j => E⁻¹ • p n (k n) j,fun n j => E⁻¹ • q n (k n) j,?_,?_⟩
  · intro n j hj
    obtain ⟨hp,hq⟩ := hk n (k n) j hj
    have Hq := cap_scale hq (inv_nonneg.mpr he.le)
    rw [inv_mul_cancel₀ he.ne'] at Hq
    exact ⟨(cap_scale hp (inv_nonneg.mpr he.le)).1,Hq.1,Hq.2⟩
  · simp only [← smul_sub]
    exact hk'

#print axioms XuGap.Compose.window
#print axioms XuGap.Compose.whole_column
end XuGap
