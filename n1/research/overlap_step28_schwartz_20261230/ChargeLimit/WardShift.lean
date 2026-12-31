import ChargeLimit.LatticeLinear
import ChargeLimit.TurningSupport
import ChargeLimit.Balance

/-! A small interval of shifted joint tests fits one compact
panel strictly inside the time-ordering chamber. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}

def shift (f : 𝓢(Points k,ℂ)) (v : Points k) (t : ℝ) :=
  f.compSubConstCLM ℂ (t • v)

lemma shift_zero (f : 𝓢(Points k,ℂ)) (v : Points k) : shift f v 0 = f := by
  ext x
  change f (x - (0:ℝ) • v) = f x
  rw [zero_smul,sub_zero]

lemma shifted (f : 𝓢(Points k,ℂ)) (v : Points k) (t : ℝ) (x : Points k) :
    shift f v t x = f (x - t • v) := rfl

theorem shift_continuous (hf : HasCompactSupport (⇑f)) (v : Points k) :
    Continuous (shift f v) := by
  let H := fun q : ℝ × Points k => q.2 + q.1 • v
  have hc : Continuous H := continuous_snd.add (continuous_fst.smul continuous_const)
  refine SchwartzKernel.continuous_family (fun q : ℝ × Points k => f (q.2-q.1 • v))
    ((f.smooth ⊤).comp (contDiff_snd.sub (contDiff_fst.smul contDiff_const))) _
    (fun _ _ => rfl) ?_
  intro a
  refine ⟨H '' (closedBall a 1 ×ˢ tsupport f),
    ((isCompact_closedBall _ _).prod hf).image hc,?_⟩
  filter_upwards [closedBall_mem_nhds a zero_lt_one] with b hb
  intro x hx
  by_contra hn
  exact hx ⟨(b,x - b • v),⟨hb,subset_tsupport _ hn⟩,sub_add_cancel _ _⟩

theorem common_panel (hf : TimeOrdered f) (v : Points k) :
    ∃ n, ∀ᶠ t : ℝ in 𝓝 0, shift f v t ∈ localTests k n := by
  let H := fun q : ℝ × Points k => q.2 + q.1 • v
  have hc : Continuous H := continuous_snd.add (continuous_fst.smul continuous_const)
  have h0 (x) (hx : x ∈ tsupport f) : H (0,x) ∈ chamber k := by
    simpa [H] using (show x ∈ chamber k from hf.2 hx)
  have ho := Rotation.uniform_open hf.1 (chamber_open k) hc h0
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp ho
  have hk := ((isCompact_closedBall 0 r).prod hf.1).image hc
  obtain ⟨n,hn⟩ := panel_covers hk (by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact hs ht x hx)
  refine ⟨n,?_⟩
  filter_upwards [closedBall_mem_nhds 0 hr] with t ht
  intro x hx
  by_contra he
  exact hx (hn ⟨(t,x - t • v),⟨ht,subset_tsupport _ he⟩,sub_add_cancel _ _⟩)

end ChargeLimit.LatticeWard
