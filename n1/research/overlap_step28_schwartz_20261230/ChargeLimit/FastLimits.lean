import ChargeLimit.FastDefect

/-! Uniformity on all bounded sets, and a sharper result on families
with support in a common ball. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {b : ι → ℝ} {A : ι → ℂ}
variable {S : Set 𝓢(Points k,ℂ)}

lemma Scaling.weighted (h : Scaling l n b) {T : ι → ℝ}
    (hS : Bornology.IsVonNBounded ℂ S)
    (ht : ∀ᶠ r in l, 0 ≤ T r ∧ ∀ f ∈ S, Tail (n r) (b r) j f (2*m) (T r))
    (ha : Tendsto (fun r => ‖A r‖ * (b r ^ m + T r)) l (𝓝 0)) :
    TendstoUniformlyOn (fun r f => defect k (n r) (b r) (A r) f) (fun _ => 0) l S := by
  obtain ⟨K,_,hp⟩ := bounded_controls hS (degree k+j) m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have he := ha.mul_const (factor k j m 0 * K * mass k)
  rw [zero_mul] at he
  filter_upwards [h.pos,h.spacing.eventually (gt_mem_nhds zero_lt_one),
    ht,he.eventually (gt_mem_nhds hε)] with r hr hb hT hl
  intro f hf
  rw [dist_zero_left]
  exact (error_le _ hr hb.le (hp f hf) hT.1 (hT.2 f hf)).trans_lt hl

theorem Scaling.fast (h : Scaling l n b) (k : ℕ)
    (ha : Tendsto (fun r => ‖A r‖ * b r ^ m) l (𝓝 0))
    (hv : Tendsto (fun r => ‖A r‖ * (2 / ((n r:ℝ)*b r))^j) l (𝓝 0)) :
    Tendsto (fun r => defect k (n r) (b r) (A r)) l (𝓝 0) := by
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn (RingHom.id ℂ) ℂ
    {S : Set 𝓢(Points k,ℂ) | Bornology.IsVonNBounded ℂ S}).mpr
  intro B hB
  refine h.weighted (j:=j) (m:=m) (T:=fun r => (2 / ((n r:ℝ)*b r))^j) hB ?_ ?_
  · filter_upwards [h.pos] with r hr
    exact ⟨by positivity,fun _ _ _ _ _ _ _ => le_rfl⟩
  simpa only [mul_add,add_zero] using ha.add hv

theorem Scaling.compact (h : Scaling l n b) (hS : Bornology.IsVonNBounded ℂ S)
    (hs : ∀ f ∈ S, ∀ x ∈ tsupport f, ‖x‖ ≤ R)
    (ha : Tendsto (fun r => ‖A r‖ * b r ^ m) l (𝓝 0)) :
    TendstoUniformlyOn (fun r f => defect k (n r) (b r) (A r) f) (fun _ => 0) l S := by
  refine h.weighted (j:=0) (m:=m) (T:=fun _ => 0) hS ?_ (by simpa only [add_zero])
  filter_upwards [h.period.eventually (eventually_gt_atTop (2*(R+2*m+1))),
    h.spacing.eventually (gt_mem_nhds zero_lt_one)] with r he hr
  exact ⟨le_rfl,fun f hf => no_tail (hs f hf) (by linarith)⟩

end ChargeLimit.Cubes
