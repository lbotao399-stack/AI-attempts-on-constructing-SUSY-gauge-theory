import ChargeLimit.AsymptoticEnvelope

/-! The limsup estimate promotes convergence on a dense family
of columns to convergence on the entire family. There need not be
any joint cutoff after which all the estimates hold. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {L : Regulators} {l : Fin k → Paper.Field}

def stable (L : Regulators) (l : Fin k → Paper.Field) : Submodule ℂ 𝓢(Bundle k,ℂ) where
  carrier := {φ | ∃ r, (φ,r) ∈ columns L l ∧ ∃ z, Tendsto r atTop (𝓝 z)}
  zero_mem' := ⟨0,(columns L l).zero_mem,0,tendsto_const_nhds⟩
  add_mem' := by
    rintro _ _ ⟨r,hr,u,hu⟩ ⟨s,hs,v,hv⟩
    exact ⟨r+s,(columns L l).add_mem hr hs,u+v,hu.add hv⟩
  smul_mem' := by
    rintro z _ ⟨r,hr,u,hu⟩
    exact ⟨z • r,(columns L l).smul_mem _ hr,z • u,hu.const_smul z⟩

theorem cauchy_columns (h : Asymptotic L)
    (hd : Dense (stable L l : Set 𝓢(Bundle k,ℂ)))
    {φ : 𝓢(Bundle k,ℂ)} {r : ℕ → ℂ} (hr : (φ,r) ∈ columns L l) :
    CauchySeq r := by
  obtain ⟨p,hp,he⟩ := h l
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hq : 0 < ε/6 := by positivity
  have hc : Continuous fun y => p (φ-y) := hp.comp (continuous_const.sub continuous_id)
  have ht : ∀ᶠ y in 𝓝 φ, p (φ-y) < ε/6 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hq))
  obtain ⟨ψ,hψ,hd'⟩ := mem_closure_iff_nhds.mp (hd φ) _ ht
  change p (φ-ψ) < ε/6 at hψ
  obtain ⟨s,hs,u,hu⟩ := hd'
  have hm := he _ ((columns L l).sub_mem hr hs) _ hq
  obtain ⟨N,hN⟩ := eventually_atTop.1 hm
  have hb (j : ℕ) (hj : N ≤ j) : dist (r j) (s j) < ε/3 := by
    rw [dist_eq_norm]
    have ha : ‖r j-s j‖ ≤ p (φ-ψ) + ε/6 := hN _ hj
    linarith
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq (ε/3) (by positivity)
  refine ⟨max N M,fun i hi j hj => (dist_triangle4 _ (s i) (s j) _).trans_lt ?_⟩
  have hi := max_le_iff.mp hi
  have hj := max_le_iff.mp hj
  rw [dist_comm (s j)]
  linarith [hb i hi.1,hb j hj.1,hM i hi.2 j hj.2]

lemma stable_restricted {F : Functional k} (h : ∀ φ ∈ stable L l, F φ = 0) : Restricted F :=
  fun n g hg φ => h _ ⟨0,Submodule.subset_span (Column.outside n g hg φ),0,tendsto_const_nhds⟩

lemma stable_vanish {F : Functional k} (h : ∀ φ ∈ stable L l, F φ = 0)
    (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) (hc : CauchySeq (L.correlation l f)) :
    project l (continuation F) f = 0 := by
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  rw [(wick_test l hf).choose_spec _ (stable_restricted h)]
  exact h _ ⟨_,Submodule.subset_span (Column.ordered f hf),z,hz⟩

end ChargeLimit.Reconstruction
